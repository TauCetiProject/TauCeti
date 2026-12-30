/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Dual
import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Pinning.PositiveRoot
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.Lie.Sl2.Spectrum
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

For a closed subgroup `B` that is not a Borel subgroup the statement can fail: in `SL₂`, with `B`
the whole group, the simple roots are `α` and `-α`.

## Main declarations

* `TauCeti.SplitMaximalTorus.linearIndepOn_isSimpleRoot`: the simple roots of a Borel subgroup which
  contains a split maximal torus are linearly independent.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §§8.5 and 10.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

open Module

namespace TauCeti.SplitMaximalTorus

universe u

/-- A family `e` is linearly independent over `ℤ` if it has Cartan integers `N j i`, additive in
`e i`, which are nonpositive for `i ≠ j` and symmetrized by a weighted sum of squares, together with
a vector `t` that is positive on the family. -/
private theorem linearIndependent_of_two_mul_sum_eq {ι S X : Type*} [Fintype S] [AddCommGroup X]
    {e : ι → X} {m : S → ℕ} {n : ι → S → ℤ} {N : ι → ι → ℤ} {t : S → ℤ} (hm : ∀ s, 0 < m s)
    (hpos : ∀ i, 0 < ∑ s, m s * (n i s * n i s))
    (hN : ∀ i j, 2 * ∑ s, m s * (n i s * n j s) = N j i * ∑ s, m s * (n i s * n i s))
    (hN₀ : Pairwise fun i j ↦ N j i ≤ 0) (ht : ∀ i, 0 < ∑ s, m s * (n i s * t s))
    (hadd : ∀ (I : Finset ι) (a : ι → ℤ), ∑ i ∈ I, a i • e i = 0 →
      ∀ j, ∑ i ∈ I, a i * N j i = 0) : LinearIndependent ℤ e := by
  let v (i : ι) (s : S) : ℚ := n i s
  let b : LinearMap.BilinForm ℚ (S → ℚ) :=
    ∑ s, (m s : ℚ) • LinearMap.BilinForm.linMulLin (LinearMap.proj s) (LinearMap.proj s)
  have hb (x y : S → ℚ) : b x y = ∑ s, m s * (x s * y s) := by
    simp [b, LinearMap.sum_apply]
  have hbv (i j : ι) : b (v i) (v j) = ((∑ s, m s * (n i s * n j s) : ℤ) : ℚ) := by
    simp [hb, v]
  have hb₀ : b.toQuadraticMap.PosDef := fun x hx ↦ by
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hx
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hb]
    exact Finset.sum_pos' (fun s _ ↦ mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _))
      ⟨s, Finset.mem_univ s, mul_pos (Nat.cast_pos.mpr (hm s)) (mul_self_pos.mpr hs)⟩
  have hv : LinearIndependent ℚ v := by
    refine LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero b hb₀
      (LinearMap.flip b fun s ↦ (t s : ℚ)) v (fun i ↦ ?_) fun i j hij ↦ ?_
    · rw [LinearMap.flip_apply, hb]
      simp only [v]
      exact_mod_cast ht i
    · have := mul_nonpos_of_nonpos_of_nonneg (hN₀ hij) (hpos i).le
      dsimp only
      rw [hbv, Int.cast_nonpos]
      linarith [hN i j]
  refine linearIndependent_iff'.mpr fun I a ha i hi ↦ ?_
  let q (i : ι) : ℚ := b (v i) (v i)
  have hq (i : ι) : 0 < q i := by
    simp only [q, hbv]
    exact_mod_cast hpos i
  -- The combination `u` of the `v i` is orthogonal to every `v j`, hence to itself.
  have hu (j : ι) : b (∑ i ∈ I, (a i / q i) • v i) (v j) = 0 := by
    have h2 (i : ι) : 2 * (a i / q i * b (v i) (v j)) = (a i * N j i : ℤ) := by
      have h : 2 * b (v i) (v j) = N j i * q i := by
        simp only [q, hbv]
        exact_mod_cast hN i j
      rw [mul_left_comm, h, mul_comm (N j i : ℚ), ← mul_assoc, div_mul_cancel₀ _ (hq i).ne',
        Int.cast_mul]
    rw [map_sum, LinearMap.sum_apply]
    refine (mul_eq_zero_iff_left two_ne_zero).mp ?_
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, h2]
    exact_mod_cast hadd I a ha j
  have hu₀ : ∑ i ∈ I, (a i / q i) • v i = 0 := by
    refine hb₀.anisotropic _ ?_
    rw [LinearMap.BilinMap.toQuadraticMap_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hu, smul_zero]
  have := linearIndependent_iff'.mp hv I _ hu₀ i hi
  exact_mod_cast (div_eq_zero_iff.mp this).resolve_right (hq i).ne'

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- The nontrivial weights of `T` on the Lie algebra. -/
private noncomputable abbrev weights (T : SplitMaximalTorus k H r) :=
  (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).toFinset

/-- The dimension of a weight space of `T` on the Lie algebra. -/
private noncomputable abbrev mult (T : SplitMaximalTorus k H r) (s : T.weights) : ℕ :=
  finrank k (Derivation.adjointWeightSpace T.coordinateMap.hom s.val)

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
  classical
  rw [LieModule.traceForm_apply_apply, LinearMap.trace_eq_sum_finrank_mul_of_isInternal
    (by convert Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom)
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

private theorem IsPositiveRoot.nonempty_rootTriple
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : T.IsPositiveRoot B α) : Nonempty (T.RootTriple α) := by
  obtain ⟨x, hx, hx₀⟩ := hα.exists_mem_ne_zero
  obtain ⟨h, hh, y, hy, t⟩ :=
    T.exists_isSl2Triple_of_mem_adjointWeightSpace hH hα.ne_zero hx hx₀
  obtain ⟨c, hc⟩ := T.exists_forall_lie_eq_smul hH hh
  have hn (s : T.weights) : ∃ n : ℤ, c (Multiplicative.toAdd s.val) = n := by
    obtain ⟨z, hz, hz₀⟩ := (Submodule.ne_bot_iff _).mp
      (Derivation.mem_nontrivialAdjointWeights.mp ((Set.Finite.mem_toFinset _).mp s.property)).2
    exact exists_int_of_lie_h_eq_smul t (hc _ z hz) hz₀
  choose n hn using hn
  exact ⟨h, x, y, t, hx, hy, c, hc, n, hn⟩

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

/-- The semisimple element of the `sl₂`-triple of a simple root acts on the root space of any other
simple root by a nonpositive integer, since the difference of the two is not a root. -/
private theorem IsSimpleRoot.exists_c_eq_neg_natCast
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) {α β : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsSimpleRoot B α)
    (hβ : T.IsSimpleRoot B β) (hαβ : α ≠ β) (d : T.RootTriple β) : ∃ n : ℕ, d.c α = -n := by
  obtain ⟨z, hz, hz₀⟩ := hα.isPositiveRoot.exists_mem_ne_zero
  have hbot : Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (-β + α)) =
      ⊥ := by
    by_contra hne
    have hw : Multiplicative.ofAdd (-β + α) ∈
        Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
      Derivation.mem_nontrivialAdjointWeights.mpr
        ⟨fun h ↦ hαβ (neg_add_eq_zero.mp (ofAdd_eq_one.mp h)).symm, hne⟩
    have hH' := reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr hH
    by_cases hpos : T.IsPositiveRoot B (-β + α)
    · exact ((T.isSimpleRoot_iff B α).mp hα).2 _ _ hβ.isPositiveRoot hpos (by abel)
    · exact ((T.isSimpleRoot_iff B β).mp hβ).2 _ _ hα.isPositiveRoot
        ((T.isPositiveRoot_neg_iff hH' hB hBT hw).mpr hpos) (by abel)
  have hyz : ⁅d.y, z⁆ = 0 := by
    have := Derivation.lie_mem_adjointWeightSpace_ofAdd (A := ULift.{u} (Fin r) →₀ ℤ) rfl d.y_mem hz
    exact (Submodule.mem_bot k).mp (hbot.le this)
  obtain ⟨n, hn⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := d.isSl2Triple.symm)
    (μ := -d.c α) ⟨hz₀, by rw [neg_lie, d.lie_eq α z hz, neg_smul], hyz⟩
  exact ⟨n, by rw [← hn, neg_neg]⟩

private theorem linearIndepOn_isSimpleRoot_of_field
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) : LinearIndepOn ℤ id {α | T.IsSimpleRoot B α} := by
  obtain ⟨t, ht⟩ := T.exists_isPositiveRoot_iff_pos
    (reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr hH) hB hBT
  let d (α : {α // T.IsSimpleRoot B α}) : T.RootTriple α.val :=
    (α.property.isPositiveRoot.nonempty_rootTriple hH).some
  have hroot (α : {α // T.IsSimpleRoot B α}) :=
    ((T.isPositiveRoot_iff B α.val).mp α.property.isPositiveRoot).1
  let s (α : {α // T.IsSimpleRoot B α}) : T.weights :=
    ⟨Multiplicative.ofAdd α.val, (Set.Finite.mem_toFinset _).mpr (hroot α)⟩
  have hs (α β) : (d β).c α.val = (d β).n (s α) := (d β).c_eq (s α)
  have hm (s : T.weights) : 0 < T.mult s :=
    Submodule.one_le_finrank_iff.mpr
      (Derivation.mem_nontrivialAdjointWeights.mp ((Set.Finite.mem_toFinset _).mp s.property)).2
  have hpos (α) : 0 < ∑ s, (T.mult s : ℤ) * ((d α).n s * (d α).n s) := by
    have hn : (d α).n (s α) = 2 := by
      apply Int.cast_injective (α := k)
      rw [← hs, (d α).c_self, Int.cast_ofNat]
    exact Finset.sum_pos' (fun s _ ↦ mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _))
      ⟨s α, Finset.mem_univ _, mul_pos (Nat.cast_pos.mpr (hm _)) (by rw [hn]; decide)⟩
  refine linearIndependent_of_two_mul_sum_eq (N := fun β α ↦ (d β).n (s α))
    (t := fun s ↦ t (Multiplicative.toAdd s.val)) hm hpos
    (fun α β ↦ (d α).two_mul_sum_eq (d β).lie_eq (d β).c_eq (hs α β))
    (fun α β hαβ ↦ ?_) (fun α ↦ ?_) fun I a ha β ↦ ?_
  · obtain ⟨m, hm⟩ := α.property.exists_c_eq_neg_natCast hH hB hBT β.property
      (fun h ↦ hαβ (Subtype.ext h)) (d β)
    have : (d β).n (s α) = -m := by
      apply Int.cast_injective (α := k)
      rw [← hs, hm, Int.cast_neg, Int.cast_natCast]
    exact this.le.trans (by simp)
  · obtain ⟨h', hh'⟩ := T.exists_forall_lie_eq_apply_smul ((Int.castAddHom k).comp t)
    have h2 := (d α).two_mul_sum_eq hh' (fun _ ↦ rfl) (N := t α.val) rfl
    have := mul_pos (((ht _ (hroot α)).2).mp α.property.isPositiveRoot) (hpos α)
    omega
  · have := congrArg (d β).c ha
    rw [map_sum, map_zero] at this
    apply Int.cast_injective (α := k)
    rw [Int.cast_sum, Int.cast_zero, ← this]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_zsmul, id, hs, zsmul_eq_mul, Int.cast_mul]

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
