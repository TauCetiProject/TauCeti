/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Pinning.PositiveRoot
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.LinearAlgebra.BilinearForm.SymmetrizedGram
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
import TauCeti.LinearAlgebra.Trace.Submodule

/-!
# Linear independence of the simple roots

Let `G` be a reductive group over a domain of characteristic zero, with a split maximal torus `T`
and a Borel subgroup `B` which contains `T`. The simple roots of `(G, B, T)` are the positive roots
which are not sums of two positive roots. This file proves that they are linearly independent over
`ℤ` in the character lattice of `T`.

After scalar extension to the fraction field this is the usual argument with a positive definite
form for which distinct simple roots make non-acute angles. The form comes from the trace form `κ`
of the Lie algebra of `G`. Choose an `sl₂`-triple `(h_α, x_α, y_α)` of root vectors for each simple
root `α`. The element `h_α` acts on the weight spaces of `T` by integers, so the numbers
`κ(h_α, h_β)` are integers, and they are the values of a sum of squares, weighted by the dimensions
of the root spaces. The invariance of `κ` gives `2 κ(h_α, h_β) = α(h_β) κ(h_α, h_α)`, and
`α(h_β) ≤ 0` for distinct simple roots since `α - β` is not a root.

The form also shows that the matrix of the integers `α(h_β)` is invertible over the fraction field.
Hence the elements `h_α`, which are the simple coroots in the Lie algebra, are linearly independent
too.

For a closed subgroup `B` that is not a Borel subgroup the statement can fail: in `SL₂`, with `B`
the whole group, the simple roots are `α` and `-α`.

## Main declarations

* `TauCeti.SplitMaximalTorus.linearIndepOn_isSimpleRoot`: the simple roots of a Borel subgroup which
  contains a split maximal torus are linearly independent.
* `TauCeti.SplitMaximalTorus.linearIndependent_of_isSl2Triple`: so are the simple coroots in
  `Lie G`, over a field of characteristic zero.
* `TauCeti.SplitMaximalTorus.IsSimpleRoot.adjointWeightSpace_sub_eq_bot`: the difference of two
  simple roots is not a root.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §§8.5 and 10.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

open Module

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- The nontrivial weights of `T` on the Lie algebra. -/
private noncomputable abbrev weights (T : SplitMaximalTorus k H r) :=
  (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).toFinset

/-- The dimension of a weight space of `T` on the Lie algebra. -/
private noncomputable abbrev mult (T : SplitMaximalTorus k H r) (s : T.weights) : ℕ :=
  finrank k (Derivation.adjointWeightSpace T.coordinateMap.hom s.val)

/-- Twice the sum of squares on the functions on the nontrivial weights of `T`, weighted by the
dimensions of the weight spaces. -/
private noncomputable def weightForm (T : SplitMaximalTorus k H r) :
    LinearMap.BilinForm ℤ (T.weights → ℤ) :=
  ∑ s, (2 * T.mult s : ℤ) • LinearMap.BilinForm.linMulLin (LinearMap.proj s) (LinearMap.proj s)

private theorem weightForm_apply (T : SplitMaximalTorus k H r) (x y : T.weights → ℤ) :
    T.weightForm x y = 2 * ∑ s, T.mult s * (x s * y s) := by
  simp [weightForm, LinearMap.sum_apply, Finset.mul_sum, mul_assoc]

private theorem posDef_weightForm (T : SplitMaximalTorus k H r) :
    T.weightForm.toQuadraticMap.PosDef := by
  have : T.weightForm.toQuadraticMap =
      QuadraticMap.weightedSumSquares ℤ fun s ↦ (2 * T.mult s : ℤ) := by
    ext x
    simp [weightForm_apply, Finset.mul_sum, mul_assoc]
  rw [this, QuadraticMap.posDef_weightedSumSquares_iff]
  exact fun s ↦ mul_pos two_pos (Nat.cast_pos.mpr (Submodule.one_le_finrank_iff.mpr
    (Derivation.mem_nontrivialAdjointWeights.mp ((Set.Finite.mem_toFinset _).mp s.property)).2))

/-- The trace form of the Lie algebra at two elements which act on the weight spaces of `T` by
integers. -/
private theorem traceForm_eq_sum (T : SplitMaximalTorus k H r)
    {h h' : Dual k (Bialgebra.CotangentSpace k H)} {c c' : (ULift.{u} (Fin r) →₀ ℤ) →+ k}
    (hc : ∀ χ, ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ),
      ⁅h, x⁆ = c χ • x)
    (hc' : ∀ χ, ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ),
      ⁅h', x⁆ = c' χ • x) {n n' : T.weights → ℤ}
    (hn : ∀ s, c (Multiplicative.toAdd s.val) = n s)
    (hn' : ∀ s, c' (Multiplicative.toAdd s.val) = n' s) :
    LieModule.traceForm k (Dual k (Bialgebra.CotangentSpace k H))
        (Dual k (Bialgebra.CotangentSpace k H)) h h' =
      ((∑ s, T.mult s * (n s * n' s) : ℤ) : k) := by
  have hW : DirectSum.IsInternal fun χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) ↦
      Derivation.adjointWeightSpace T.coordinateMap.hom χ := by
    -- `convert` replaces the classical `DecidableEq` instance of the lemma by the one found here.
    convert Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom
  rw [LieModule.traceForm_apply_apply, LinearMap.trace_eq_sum_finrank_mul_of_isInternal hW
    (WellFoundedGT.finite_ne_bot_of_iSupIndep hW.submodule_iSupIndep)
    (a := fun χ ↦ c (Multiplicative.toAdd χ) * c' (Multiplicative.toAdd χ)) (fun χ x hx ↦ ?_)
    (s := T.weights) fun χ hχ hχ₀ ↦ ?_]
  · push_cast
    exact (Finset.sum_coe_sort _ _).symm.trans
      (Finset.sum_congr rfl fun s _ ↦ by rw [← hn, ← hn'])
  · rw [LinearMap.comp_apply, LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply,
      hc' χ.toAdd x hx, lie_smul, hc χ.toAdd x hx, smul_smul, mul_comm]
  · refine (Set.Finite.mem_toFinset _).mpr (Derivation.mem_nontrivialAdjointWeights.mpr
      ⟨fun h ↦ left_ne_zero_of_mul hχ₀ ?_, hχ⟩)
    rw [h, toAdd_one, map_zero]

variable [CharZero k]

/-- An `sl₂`-triple of a root `α`, with the integers by which its semisimple element acts on the
weight spaces of `T`. -/
private structure RootTriple (T : SplitMaximalTorus k H r) (α : ULift.{u} (Fin r) →₀ ℤ) where
  (h x y : Dual k (Bialgebra.CotangentSpace k H))
  isSl2Triple : IsSl2Triple h x y
  x_mem : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)
  y_mem : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (-α))
  c : (ULift.{u} (Fin r) →₀ ℤ) →+ k
  lie_eq : ∀ χ, ∀ z ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ),
    ⁅h, z⁆ = c χ • z
  n : T.weights → ℤ
  c_eq : ∀ s, c (Multiplicative.toAdd s.val) = n s

/-- Every `sl₂`-triple of root vectors of `α` and `-α` acts on the weight spaces by integers. -/
private theorem exists_rootTriple_h_eq
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {T : SplitMaximalTorus k H r} {α : ULift.{u} (Fin r) →₀ ℤ}
    {h x y : Dual k (Bialgebra.CotangentSpace k H)} (t : IsSl2Triple h x y)
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (-α))) :
    ∃ d : T.RootTriple α, d.h = h := by
  have hh : h ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 := by
    rw [← t.lie_e_f, ← ofAdd_zero]
    exact Derivation.lie_mem_adjointWeightSpace_ofAdd (add_neg_cancel α) hx hy
  obtain ⟨c, hc⟩ := T.exists_forall_lie_eq_smul hH hh
  have hn (s : T.weights) : ∃ n : ℤ, c (Multiplicative.toAdd s.val) = n := by
    obtain ⟨z, hz, hz₀⟩ := (Submodule.ne_bot_iff _).mp
      (Derivation.mem_nontrivialAdjointWeights.mp ((Set.Finite.mem_toFinset _).mp s.property)).2
    exact exists_int_of_lie_h_eq_smul t (hc _ z hz) hz₀
  choose n hn using hn
  exact ⟨⟨h, x, y, t, hx, hy, c, hc, n, hn⟩, rfl⟩

private theorem IsPositiveRoot.nonempty_rootTriple
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : T.IsPositiveRoot B α) : Nonempty (T.RootTriple α) := by
  obtain ⟨x, hx, hx₀⟩ := hα.exists_mem_ne_zero
  obtain ⟨h, -, y, hy, t⟩ :=
    T.exists_isSl2Triple_of_mem_adjointWeightSpace hH hα.ne_zero hx hx₀
  exact ⟨(exists_rootTriple_h_eq hH t hx hy).choose⟩

namespace RootTriple

variable {T : SplitMaximalTorus k H r} {α : ULift.{u} (Fin r) →₀ ℤ}

omit [CharZero k] in
private theorem c_self (d : T.RootTriple α) : d.c α = 2 :=
  d.isSl2Triple.eq_two_of_lie_h_e_eq_smul (d.lie_eq α _ d.x_mem)

/-- If `h'` acts on the weight spaces of `T` through `c'`, then `2 κ(h_α, h') = c'(α) κ(h_α, h_α)`
for the trace form `κ`. -/
private theorem two_mul_sum_eq (d : T.RootTriple α)
    {h' : Dual k (Bialgebra.CotangentSpace k H)}
    {c' : (ULift.{u} (Fin r) →₀ ℤ) →+ k}
    (hc' : ∀ χ, ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ),
      ⁅h', x⁆ = c' χ • x) {n' : T.weights → ℤ}
    (hn' : ∀ s, c' (Multiplicative.toAdd s.val) = n' s) {N : ℤ} (hN : c' α = N) :
    2 * ∑ s, T.mult s * (d.n s * n' s) = N * ∑ s, T.mult s * (d.n s * d.n s) := by
  let κ := LieModule.traceForm k (Dual k (Bialgebra.CotangentSpace k H))
    (Dual k (Bialgebra.CotangentSpace k H))
  -- The invariance of `κ` gives `κ(h_α, h') = c'(α) κ(x_α, y_α)`.
  have hκ {h' : Dual k (Bialgebra.CotangentSpace k H)} {c' : (ULift.{u} (Fin r) →₀ ℤ) →+ k}
      (hc' : ∀ χ, ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ),
        ⁅h', x⁆ = c' χ • x) : κ d.h h' = c' α * κ d.x d.y := by
    simp only [κ]
    rw [← d.isSl2Triple.lie_e_f, LieModule.traceForm_apply_lie_apply, ← lie_skew, hc' _ _ d.y_mem,
      map_neg c', neg_smul, neg_neg, map_smul, smul_eq_mul]
  apply Int.cast_injective (α := k)
  rw [Int.cast_mul, Int.cast_mul, ← T.traceForm_eq_sum d.lie_eq hc' d.c_eq hn',
    ← T.traceForm_eq_sum d.lie_eq d.lie_eq d.c_eq d.c_eq, hκ hc', hκ d.lie_eq, d.c_self, hN]
  push_cast
  ring

end RootTriple

/-- **The difference of two simple roots is not a root**: the corresponding weight space of `Lie G`
is zero. -/
theorem IsSimpleRoot.adjointWeightSpace_sub_eq_bot
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) {α β : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsSimpleRoot B α)
    (hβ : T.IsSimpleRoot B β) (hαβ : α ≠ β) :
    Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (α - β)) = ⊥ := by
  by_contra hne
  have hw : Multiplicative.ofAdd (α - β) ∈
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
    Derivation.mem_nontrivialAdjointWeights.mpr
      ⟨fun h ↦ hαβ (sub_eq_zero.mp (ofAdd_eq_one.mp h)), hne⟩
  have hH' := reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr hH
  by_cases hpos : T.IsPositiveRoot B (α - β)
  · exact ((T.isSimpleRoot_iff B α).mp hα).2 _ _ hβ.isPositiveRoot hpos (by abel)
  · exact ((T.isSimpleRoot_iff B β).mp hβ).2 _ _ hα.isPositiveRoot
      ((T.isPositiveRoot_neg_iff hH' hB hBT hw).mpr hpos) (by abel)

/-- The semisimple element of the `sl₂`-triple of a simple root acts on the root space of any other
simple root by a nonpositive integer, since the difference of the two is not a root. -/
private theorem IsSimpleRoot.exists_c_eq_neg_natCast
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) {α β : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsSimpleRoot B α)
    (hβ : T.IsSimpleRoot B β) (hαβ : α ≠ β) (d : T.RootTriple β) : ∃ n : ℕ, d.c α = -n := by
  obtain ⟨z, hz, hz₀⟩ := hα.isPositiveRoot.exists_mem_ne_zero
  have hyz : ⁅d.y, z⁆ = 0 := (Submodule.mem_bot k).mp <|
    (hα.adjointWeightSpace_sub_eq_bot hH hB hBT hβ hαβ).le <|
      Derivation.lie_mem_adjointWeightSpace_ofAdd (A := ULift.{u} (Fin r) →₀ ℤ)
        (neg_add_eq_sub β α) d.y_mem hz
  obtain ⟨n, hn⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := d.isSl2Triple.symm)
    (μ := -d.c α) ⟨hz₀, by rw [neg_lie, d.lie_eq α z hz, neg_smul], hyz⟩
  exact ⟨n, by rw [← hn, neg_neg]⟩

/-- The rows of the matrix of the integers `α(h_β)`, for simple roots `α` and `β`, are linearly
independent: the weighted sum of squares `T.weightForm` symmetrizes this matrix. -/
private theorem linearIndependent_rootTriple_c
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) (d : ∀ α : {α // T.IsSimpleRoot B α}, T.RootTriple α.val)
    {N : {α // T.IsSimpleRoot B α} → {α // T.IsSimpleRoot B α} → ℤ}
    (hN : ∀ α β, (d β).c α.val = N α β) : LinearIndependent ℤ N := by
  obtain ⟨t, ht⟩ := T.exists_isPositiveRoot_iff_pos
    (reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr hH) hB hBT
  have hroot (α : {α // T.IsSimpleRoot B α}) :=
    ((T.isPositiveRoot_iff B α.val).mp α.property.isPositiveRoot).1
  have hpos (α) : 0 < T.weightForm (d α).n (d α).n := T.posDef_weightForm _ fun h ↦ by
    have := (d α).c_self.symm.trans
      ((d α).c_eq ⟨Multiplicative.ofAdd α.val, (Set.Finite.mem_toFinset _).mpr (hroot α)⟩)
    simp [h] at this
  simp only [weightForm_apply, Nat.ofNat_pos, mul_pos_iff_of_pos_left] at hpos
  refine T.weightForm.linearIndependent_of_apply_eq_mul T.posDef_weightForm
    (T.weightForm.flip fun s ↦ t (Multiplicative.toAdd s.val)) (v := fun α ↦ (d α).n) (fun α ↦ ?_)
    hpos (fun α β ↦ ?_) fun α β hαβ ↦ ?_
  · obtain ⟨h', hh'⟩ := Derivation.exists_forall_lie_eq_apply_smul
      (A := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom ((Int.castAddHom k).comp t)
    rw [LinearMap.BilinForm.flip_apply, weightForm_apply,
      (d α).two_mul_sum_eq hh' (fun _ ↦ rfl) (N := t α.val) rfl]
    exact mul_pos (((ht _ (hroot α)).2).mp α.property.isPositiveRoot) (hpos α)
  · rw [weightForm_apply, (d α).two_mul_sum_eq (d β).lie_eq (d β).c_eq (hN α β), mul_comm]
  · obtain ⟨m, hm⟩ := α.property.exists_c_eq_neg_natCast hH hB hBT β.property
      (fun h ↦ hαβ (Subtype.ext h)) (d β)
    have : N α β = -m := by
      apply Int.cast_injective (α := k)
      rw [← hN, hm, Int.cast_neg, Int.cast_natCast]
    simp [this]

omit [CharZero k] in
/-- The semisimple element of the `sl₂`-triple of a simple root acts on the root space of every
simple root by an integer. -/
private theorem IsSimpleRoot.exists_c_eq_intCast {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
    {α β : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsSimpleRoot B α) (d : T.RootTriple β) :
    ∃ N : ℤ, d.c α = N :=
  ⟨_, d.c_eq ⟨Multiplicative.ofAdd α, (Set.Finite.mem_toFinset _).mpr
    ((T.isPositiveRoot_iff B α).mp hα.isPositiveRoot).1⟩⟩

/-- **The simple coroots are linearly independent.** Let `G` be a reductive group over a field of
characteristic zero, with a split maximal torus `T` and a Borel subgroup `B` containing `T`. For
each simple root `α` let `(h_α, x_α, y_α)` be an `sl₂`-triple of root vectors of `α` and `-α`. Then
the elements `h_α` of `Lie G` are linearly independent. -/
theorem linearIndependent_of_isSl2Triple
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal)
    {h x y : {α // T.IsSimpleRoot B α} → Dual k (Bialgebra.CotangentSpace k H)}
    (t : ∀ α, IsSl2Triple (h α) (x α) (y α))
    (hx : ∀ α, x α ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α.val))
    (hy : ∀ α, y α ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom
        (Multiplicative.ofAdd (-α.val : ULift.{u} (Fin r) →₀ ℤ))) :
    LinearIndependent k h := by
  classical
  choose d hd using fun α ↦ exists_rootTriple_h_eq hH (t α) (hx α) (hy α)
  choose N hN using fun α β : {α // T.IsSimpleRoot B α} ↦ α.property.exists_c_eq_intCast (d β)
  have hli := linearIndependent_rootTriple_c hH hB hBT d hN
  have hfin : {α | T.IsSimpleRoot B α}.Finite :=
    ((Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).preimage
      Multiplicative.ofAdd.injective.injOn).subset fun α hα ↦
        ((T.isPositiveRoot_iff B α).mp (IsSimpleRoot.isPositiveRoot hα)).1
  have := hfin.to_subtype
  have := Fintype.ofFinite {α // T.IsSimpleRoot B α}
  -- The matrix of the integers `α(h_β)` is invertible over `k`, so its columns are independent.
  have hrow : LinearIndependent k (Matrix.of fun α β ↦ (N α β : k)).row :=
    (linearIndependent_algebraMap_comp_iff (S := k)).mpr hli
  have hcol := Matrix.linearIndependent_col_iff_isUnit.mpr
    (Matrix.linearIndependent_row_iff_isUnit.mp hrow)
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦
    Fintype.linearIndependent_iff.mp hcol g <| funext fun α ↦ ?_
  -- Let the relation `hg` act on the root vector `x_α`.
  have h0 := congrArg (⁅·, x α⁆) hg
  simp only [zero_lie, sum_lie, smul_lie, ← hd, (d _).lie_eq _ _ (hx α), smul_smul,
    ← Finset.sum_smul] at h0
  simpa [hN] using (smul_eq_zero.mp h0).resolve_right (t α).e_ne_zero

private theorem linearIndepOn_isSimpleRoot_of_field
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) : LinearIndepOn ℤ id {α | T.IsSimpleRoot B α} := by
  let d (α : {α // T.IsSimpleRoot B α}) : T.RootTriple α.val :=
    (α.property.isPositiveRoot.nonempty_rootTriple hH).some
  choose N hN using fun α β : {α // T.IsSimpleRoot B α} ↦ α.property.exists_c_eq_intCast (d β)
  refine linearIndependent_iff'.mpr fun I a ha ↦
    linearIndependent_iff'.mp (linearIndependent_rootTriple_c hH hB hBT d hN) I a <|
      funext fun β ↦ ?_
  -- Apply the additive function `χ ↦ χ(h_β)` to the relation `ha`.
  have := congrArg (d β).c ha
  rw [map_sum, map_zero] at this
  apply Int.cast_injective (α := k)
  rw [Pi.zero_apply, Int.cast_zero, ← this, Finset.sum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, map_zsmul, id, hN, zsmul_eq_mul]

/-- **The simple roots are linearly independent.** Let `G` be a reductive group over a domain of
characteristic zero, with a split maximal torus `T` and a Borel subgroup `B` containing `T`. The
simple roots of `(G, B, T)` are linearly independent over `ℤ` in the character lattice of `T`. -/
theorem linearIndepOn_isSimpleRoot {R : Type u} [CommRing R] [IsDomain R] [CharZero R]
    {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ}
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    (T : SplitMaximalTorus R H r) {B : HopfIdeal R H} (hB : B.IsBorelOver R H)
    (hBT : B ≤ T.definingIdeal) : LinearIndepOn ℤ id {α | T.IsSimpleRoot B α} := by
  let K := FractionRing R
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R K)
  have h := (T.baseChange K).linearIndepOn_isSimpleRoot_of_field
    (hH.baseChange K).reductiveCommHopfAlgProperty (hB.baseChange K) <| by
      rw [definingIdeal_baseChange]
      exact CommHopfAlgCat.baseChangeHopfIdeal_mono hBT
  simpa only [isSimpleRoot_baseChange_iff] using h

end TauCeti.SplitMaximalTorus
