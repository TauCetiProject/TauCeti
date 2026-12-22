/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.LineParahoric.Basic
public import TauCeti.RepresentationTheory.Level.Algebra
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.LineParahoric.Trace
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.LocalRep
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Traces at a level from traces at the level cut at one split place

Let `K` be a subgroup of the finite adelic unitary group `G_f` whose component at a split place `w`
is `GL_n(𝒪_w)`, that is, `K` contains the image of `GL_n(𝒪_w)` under the embedding
`ι_w : GL_n(E_w) → G_f`, and the components at `w` of the elements of `K` lie in `GL_n(𝒪_w)`. Let
`J ⊆ GL_n(𝒪_w)` be the stabiliser of the line of a coordinate vector modulo `w`
(`HeckeRing.GLn.lineParahoric`) and `K' = {k ∈ K | k_w ∈ J}`.

Let `a` be an element of the group algebra of `G_f` that preserves the `K`-fixed vectors in every
representation (`Submonoid.universalLevelAlgebra`) and is supported on elements with component at
`w` in `GL_n(𝒪_w)`. If `K` is compact and open, the first condition says that the test function
`a ⋆ 1_K` is bi-invariant under `K`
(`TauCeti.mem_universalLevelAlgebra_iff_convIndicator_mul_left`). Let `a'` be the element obtained
from `a` by removing the components at `w` and its conjugate, and let `u` be the sum of
representatives of the left cosets of `J` in `J diag(1, …, ϖ, …, 1) J`. If `ρ` is a unitary
representation of `G_f` whose space `ρ^{K'}` of `K'`-fixed vectors is finite-dimensional, the traces
of `ι_w(u) ^ m * a' ^ l`, `l, m ≥ 1`, on `ρ^{K'}` determine the trace of `a` on the space `ρ^K` of
`K`-fixed vectors.

On the support of the test functions of `ι_w(u) ^ m * a' ^ l` the component at `w` lies in
`supp(u ^ m) J`. So a comparison of traces for test functions restricted at `w` in this way gives
one for `a`, without a restriction at `w`.

## Main result

* `TauCeti.finiteAdelicUnitaryGroup.trace_eq_of_trace_cut_eq`: if the traces of
  `ι_w(u) ^ m * a' ^ l` on `ρ^{K'}` and `ρ'^{K'}` agree for all `l, m ≥ 1`, then `a` has the same
  trace on `ρ^K` and on `ρ'^K`.

The proof applies `Representation.trace_integralGL_eq_of_trace_lineParahoric_eq` to the
representation of `GL_n(E_w)` on the vectors fixed by the part of `K` away from `w`.

## Attribution

Adapted from `New.offAction`, `New.mem_levelSpace_cutLevel_iff`, `New.asAlgebraHom_offRep_apply` and
`New.trace_eq_of_trace_cutLevel_eq` in `src/Lib/Adelic/TraceFormula/LevelCut.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descended from https://github.com/lsernau/grh-lean.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField MonoidAlgebra
  Representation HeckeRing.GLn IsLocalRing
open scoped NumberField.AdeleRing InnerProductSpace

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)}

/-- Removing the components at `w` and its conjugate. -/
private abbrev off (E ι : Type*) [Field E] [NumberField E] [IsCMField E] [Fintype ι]
    [DecidableEq ι] (w : HeightOneSpectrum (𝓞 E)) :
    finiteAdelicUnitaryGroup E ι →* finiteAdelicUnitaryGroup E ι :=
  cut E ι ({w, w.conjPlace}ᶜ : Set (HeightOneSpectrum (𝓞 E))) (preimage_conjPlace_compl_pair w)

section Module

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  (ρ : Representation ℂ (finiteAdelicUnitaryGroup E ι) M)

/-- The vectors fixed by the elements of `K` with their components at `w` and its conjugate
removed, as a subrepresentation of the representation of `GL_n(E_w)`. -/
private def offFixed (hw : w.conjPlace ≠ w) (K : Subgroup (finiteAdelicUnitaryGroup E ι)) :
    Subrepresentation (ρ.atSplitPlace w hw) where
  toSubmodule := invariants ((ρ.comp (off E ι w)).comp K.subtype)
  apply_mem_toSubmodule x y hy := (mem_invariants _ _).2 fun k ↦ by
    have h : Commute (off E ι w k) (ofSplitPlace E ι w hw x) :=
      commute_ofSplitPlace hw (cut_mem_supportedOn _ _) x
    have hy' : ρ (off E ι w k) y = y := (mem_invariants _ _).1 hy k
    have h' := LinearMap.congr_fun (h.map ρ).eq y
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hy'] at h'
    simpa using h'

/-- A vector is fixed by the elements of `K` with component at `w` in `H` exactly when it is fixed
by the elements of `K` with their components at `w` and its conjugate removed and by `H` at `w`. -/
private theorem mem_invariants_inf_comap_iff (hw : w.conjPlace ≠ w)
    {K L : Subgroup (finiteAdelicUnitaryGroup E ι)} {I H : Subgroup (GL ι (w.adicCompletion E))}
    (hK : ∀ x ∈ I, ofSplitPlace E ι w hw x ∈ K) (hK' : ∀ k ∈ K, proj E ι w k ∈ I) (hH : H ≤ I)
    (hL : L = K ⊓ H.comap (proj E ι w)) {y : M} : y ∈ invariants (ρ.comp L.subtype) ↔
      y ∈ (offFixed ρ hw K).toSubmodule ∧ ∀ x ∈ H, ρ (ofSplitPlace E ι w hw x) y = y := by
  subst hL
  have h_mul (k : finiteAdelicUnitaryGroup E ι) := ofSplitPlace_proj_mul_cut_compl hw k
  refine ⟨fun hy ↦ ⟨(mem_invariants _ _).2 fun k ↦ ?_, fun x hx ↦ ?_⟩, fun hy ↦ ?_⟩
  · have hk : off E ι w k ∈ K := by
      have h_off : off E ι w k = (ofSplitPlace E ι w hw (proj E ι w k))⁻¹ * k :=
        eq_inv_mul_of_mul_eq (h_mul k)
      rw [h_off]
      exact K.mul_mem (K.inv_mem (hK _ (hK' _ k.property))) k.property
    refine (mem_invariants _ _).1 hy ⟨off E ι w k, hk, ?_⟩
    simp [off]
  · exact (mem_invariants _ _).1 hy ⟨_, hK x (hH hx), by simpa using hx⟩
  · refine (mem_invariants _ _).2 fun ⟨k, hk, hkH⟩ ↦ ?_
    have h_off : ρ (off E ι w k) y = y := (mem_invariants _ _).1 hy.1 ⟨k, hk⟩
    calc ρ k y = ρ (ofSplitPlace E ι w hw (proj E ι w k)) (ρ (off E ι w k) y) := by
          rw [← mul_apply_eq_comp, ← map_mul, h_mul]
      _ = y := by rw [h_off, hy.2 _ hkH]

/-- The vectors of `offFixed` fixed by `H` at `w` are the vectors of `M` fixed by the subgroup `L`
of the elements of `K` with component at `w` in `H`. -/
private def offFixedEquiv (hw : w.conjPlace ≠ w)
    {K L : Subgroup (finiteAdelicUnitaryGroup E ι)} {I H : Subgroup (GL ι (w.adicCompletion E))}
    (hK : ∀ x ∈ I, ofSplitPlace E ι w hw x ∈ K) (hK' : ∀ k ∈ K, proj E ι w k ∈ I) (hH : H ≤ I)
    (hL : L = K ⊓ H.comap (proj E ι w)) :
    invariants ((offFixed ρ hw K).toRepresentation.comp H.subtype) ≃ₗ[ℂ]
      invariants (ρ.comp L.subtype) where
  toFun y := ⟨(y : (offFixed ρ hw K).toSubmodule), by
    refine (mem_invariants_inf_comap_iff ρ hw hK hK' hH hL).2 ⟨y.val.property, fun x hx ↦ ?_⟩
    simpa using congrArg Subtype.val ((mem_invariants _ _).1 y.property ⟨x, hx⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨⟨y, ((mem_invariants_inf_comap_iff ρ hw hK hK' hH hL).1 y.property).1⟩,
    (mem_invariants _ _).2 fun x ↦ Subtype.ext <| by
      simpa using ((mem_invariants_inf_comap_iff ρ hw hK hK' hH hL).1 y.property).2 x x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An operator on the vectors of `offFixed` fixed by `H` at `w` and the operator on the vectors
fixed by `L` that act by the same operator of `M` have the same trace. -/
private theorem trace_eq_trace_of_coe_eq (hw : w.conjPlace ≠ w)
    {K L : Subgroup (finiteAdelicUnitaryGroup E ι)} {I H : Subgroup (GL ι (w.adicCompletion E))}
    (hK : ∀ x ∈ I, ofSplitPlace E ι w hw x ∈ K) (hK' : ∀ k ∈ K, proj E ι w k ∈ I) (hH : H ≤ I)
    (hL : L = K ⊓ H.comap (proj E ι w)) {C : Module.End ℂ M}
    {S : Module.End ℂ (invariants ((offFixed ρ hw K).toRepresentation.comp H.subtype))}
    (hS : ∀ y, ((S y : (offFixed ρ hw K).toSubmodule) : M) =
      C (y : (offFixed ρ hw K).toSubmodule)) :
    ∃ S' : Module.End ℂ (invariants (ρ.comp L.subtype)), (∀ y, (S' y : M) = C y) ∧
      LinearMap.trace ℂ _ S = LinearMap.trace ℂ _ S' := by
  -- The equivalence `e` does not change the underlying vector of `M`.
  let e := offFixedEquiv ρ hw hK hK' hH hL
  exact ⟨e.conj S, fun y ↦ hS (e.symm y), (LinearMap.trace_conj' S e).symm⟩

/-- On a vector fixed by a subgroup `I` at `w`, an element of the group algebra supported on
elements with component at `w` in `I` acts through its image under removal of the components at `w`
and its conjugate. -/
private theorem asAlgebraHom_off_apply (hw : w.conjPlace ≠ w)
    {I : Subgroup (GL ι (w.adicCompletion E))} {a : ℂ[finiteAdelicUnitaryGroup E ι]}
    (ha : ∀ b ∈ a.coeff.support, proj E ι w b ∈ I) {y : M}
    (hy : ∀ x ∈ I, ρ (ofSplitPlace E ι w hw x) y = y) :
    Representation.asAlgebraHom (ρ.comp (off E ι w)) a y = ρ.asAlgebraHom a y := by
  simp only [asAlgebraHom_def, lift_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun b hb ↦ congrArg _ ?_
  have h_comm : Commute (off E ι w b) (ofSplitPlace E ι w hw (proj E ι w b)) :=
    commute_ofSplitPlace hw (cut_mem_supportedOn _ _) _
  calc ρ (off E ι w b) y = ρ (off E ι w b) (ρ (ofSplitPlace E ι w hw (proj E ι w b)) y) := by
        rw [hy _ (ha b hb)]
    _ = ρ b y := by
        rw [← mul_apply_eq_comp, ← map_mul, h_comm.eq, ofSplitPlace_proj_mul_cut_compl hw b]

/-- Powers of an operator on a space of vectors of `M` act by the powers of an operator of `M`. -/
private theorem coe_coe_pow_apply {N : Submodule ℂ M} {P : Submodule ℂ N} {S : Module.End ℂ P}
    {C : Module.End ℂ M} (hS : ∀ y, ((S y : N) : M) = C (y : N)) (m : ℕ) (y : P) :
    (((S ^ m) y : N) : M) = (C ^ m) (y : N) := by
  induction m with
  | zero => simp
  | succ m hm => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hS, hm]

/-- The operator of `a`, acting through the removal of the components at `w` and its conjugate, on
the vectors of `offFixed`. -/
private def offOperator (hw : w.conjPlace ≠ w)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    {a : ℂ[finiteAdelicUnitaryGroup E ι]}
    (ha : a ∈ K.toSubmonoid.universalLevelAlgebra ℂ) :
    Module.End ℂ (offFixed ρ hw K).toSubmodule :=
  (Representation.asAlgebraHom (ρ.comp (off E ι w)) a).restrict fun y hy ↦ by
    have h := mem_levelAlgebra.1
      (Submonoid.universalLevelAlgebra_le _ (ρ.comp (off E ι w)) ha) y
    exact (mem_invariants _ _).2 fun k ↦ mem_weightSpace_comp_subgroup_subtype_one_iff.1
      (h (mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun u hu ↦
        (mem_invariants _ _).1 hy ⟨u, hu⟩)) k k.property

/-- `offOperator` commutes with the representation of `GL_n(E_w)`. -/
private theorem commute_offOperator (hw : w.conjPlace ≠ w)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    {a : ℂ[finiteAdelicUnitaryGroup E ι]}
    (ha : a ∈ K.toSubmonoid.universalLevelAlgebra ℂ)
    (g : GL ι (w.adicCompletion E)) :
    Commute (offOperator ρ hw ha) ((offFixed ρ hw K).toRepresentation g) := by
  have h : Commute (ρ (ofSplitPlace E ι w hw g))
      (Representation.asAlgebraHom (ρ.comp (off E ι w)) a) :=
    commute_asAlgebraHom_of_forall_commute _ (fun x ↦
      (commute_ofSplitPlace hw (cut_mem_supportedOn _ x) g).symm.map ρ) a
  have h_coe (y) : (offOperator ρ hw ha y : M) =
      Representation.asAlgebraHom (ρ.comp (off E ι w)) a y := LinearMap.coe_restrict_apply _ _
  refine LinearMap.ext fun y ↦ Subtype.ext ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h_coe]
  simpa [h_coe] using (LinearMap.congr_fun h.eq (y : M)).symm

/-- On the vectors of `offFixed` fixed by `J`, the double coset operator of `J t J` is the action of
the sum of the elements of a coset system, placed at `w`. -/
private theorem coe_doubleCosetOperator_offFixed (hw : w.conjPlace ≠ w)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} {J : Subgroup (GL ι (w.adicCompletion E))}
    {t : GL ι (w.adicCompletion E)} {κ : Type*} [Fintype κ] {r : κ → GL ι (w.adicCompletion E)}
    (hr : Subgroup.IsCosetSystem J J t r)
    (y : invariants ((offFixed ρ hw K).toRepresentation.comp J.subtype)) :
    ((offFixed ρ hw K).toRepresentation.doubleCosetOperator J t y : M) =
      Representation.asAlgebraHom (ρ.comp (ofSplitPlace E ι w hw)) (∑ c, single (r c) 1)
        (y : (offFixed ρ hw K).toSubmodule) := by
  rw [doubleCosetOperator_apply_eq_finsum_of_isCosetSystem hr
    (by rw [weightSpace_one]; exact y.property), finsum_eq_sum_of_fintype]
  simp

/-- The local operators attached to `a` at the places other than `w` and its conjugate, and to a
coset system at `w`, with the comparison of their traces with those of the operators of `ρ`. -/
private theorem exists_local_operators (hw : w.conjPlace ≠ w)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    {I J : Subgroup (GL ι (w.adicCompletion E))}
    (hK : ∀ x ∈ I, ofSplitPlace E ι w hw x ∈ K) (hK' : ∀ k ∈ K, proj E ι w k ∈ I) (hJ : J ≤ I)
    {t : GL ι (w.adicCompletion E)} {κ : Type*} [Fintype κ] {r : κ → GL ι (w.adicCompletion E)}
    (hr : Subgroup.IsCosetSystem J J t r) {a : ℂ[finiteAdelicUnitaryGroup E ι]}
    (ha : a ∈ K.toSubmonoid.universalLevelAlgebra ℂ)
    (ha' : ∀ b ∈ a.coeff.support, proj E ι w b ∈ I) :
    ∃ (A : Module.End ℂ (offFixed ρ hw K).toSubmodule)
      (T A₁ : Module.End ℂ (invariants ((offFixed ρ hw K).toRepresentation.comp J.subtype)))
      (A₀ : Module.End ℂ (invariants ((offFixed ρ hw K).toRepresentation.comp I.subtype))),
      (∀ g, Commute A ((offFixed ρ hw K).toRepresentation g)) ∧
      (∀ y, (T y : (offFixed ρ hw K).toSubmodule) =
        (offFixed ρ hw K).toRepresentation.doubleCosetOperator J t y) ∧
      (∀ y, (A₁ y : (offFixed ρ hw K).toSubmodule) = A y) ∧
      (∀ y, (A₀ y : (offFixed ρ hw K).toSubmodule) = A y) ∧
      (∀ S : Module.End ℂ (invariants (ρ.comp K.subtype)),
        (∀ y, (S y : M) = ρ.asAlgebraHom a y) →
          LinearMap.trace ℂ _ A₀ = LinearMap.trace ℂ _ S) ∧
      ∀ l m : ℕ, ∃ S : Module.End ℂ
          (invariants (ρ.comp (K ⊓ J.comap (proj E ι w)).subtype)),
        (∀ y, (S y : M) = ρ.asAlgebraHom
          (mapDomain (ofSplitPlace E ι w hw) ((∑ c, single (r c) 1) ^ m) *
            mapDomain (off E ι w) (a ^ l)) y) ∧
        LinearMap.trace ℂ _ (A₁ ^ l * T ^ m) = LinearMap.trace ℂ _ S := by
  let σ := (offFixed ρ hw K).toRepresentation
  let A := offOperator ρ hw ha
  have hA (g) : Commute A (σ g) := commute_offOperator ρ hw ha g
  have hA_inv (H : Subgroup (GL ι (w.adicCompletion E))) :
      ∀ y ∈ invariants (σ.comp H.subtype), A y ∈ invariants (σ.comp H.subtype) := fun y hy ↦
    (mem_invariants _ _).2 fun h ↦ (LinearMap.congr_fun (hA h).eq y).symm.trans
      (congrArg A ((mem_invariants _ _).1 hy h))
  have hAC (H) (y) : ((A.restrict (hA_inv H) y : (offFixed ρ hw K).toSubmodule) : M) =
      Representation.asAlgebraHom (ρ.comp (off E ι w)) a (y : (offFixed ρ hw K).toSubmodule) := by
    rw [LinearMap.coe_restrict_apply]
    exact LinearMap.coe_restrict_apply _ _
  let T := (σ.doubleCosetOperator J t).restrict (p := invariants (σ.comp J.subtype))
    (q := invariants (σ.comp J.subtype)) fun y hy ↦ by
      rw [← weightSpace_one] at hy ⊢
      exact doubleCosetOperator_apply_mem_weightSpace _ hy
  have hT (y) : (T y : (offFixed ρ hw K).toSubmodule) = σ.doubleCosetOperator J t y :=
    LinearMap.coe_restrict_apply _ _
  refine ⟨A, T, A.restrict (hA_inv J), A.restrict (hA_inv I), hA, hT,
    fun _ ↦ LinearMap.coe_restrict_apply _ _, fun _ ↦ LinearMap.coe_restrict_apply _ _,
    fun S hS ↦ ?_, fun l m ↦ ?_⟩
  · obtain ⟨S', hS', h_tr⟩ := trace_eq_trace_of_coe_eq ρ hw hK hK' le_rfl
      (inf_eq_left.2 hK').symm (hAC I)
    have h_eq : S' = S := LinearMap.ext fun y ↦ Subtype.ext <| by
      rw [hS', hS]
      exact asAlgebraHom_off_apply ρ hw ha' fun x hx ↦
        (mem_invariants _ _).1 y.property ⟨_, hK x hx⟩
    rw [h_tr, h_eq]
  · obtain ⟨S, hS, h_tr⟩ := trace_eq_trace_of_coe_eq ρ hw hK hK' hJ rfl
      (S := T ^ m * A.restrict (hA_inv J) ^ l) fun y ↦ by
        rw [mul_apply_eq_comp, coe_coe_pow_apply (fun y ↦ (congrArg Subtype.val (hT y)).trans
          (coe_doubleCosetOperator_offFixed ρ hw hr y)), coe_coe_pow_apply (hAC J),
          ← mul_apply_eq_comp]
    refine ⟨S, fun y ↦ ?_, (LinearMap.trace_mul_comm ℂ _ _).trans h_tr⟩
    rw [hS, map_mul, asAlgebraHom_mapDomain, asAlgebraHom_mapDomain, map_pow, map_pow]

end Module

variable {M M' : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [NormedAddCommGroup M'] [InnerProductSpace ℂ M']

/-- The representation of `GL_n(E_w)` on `offFixed` is unitary if `ρ` is. -/
private theorem inner_offFixed (hw : w.conjPlace ≠ w)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    {ρ : Representation ℂ (finiteAdelicUnitaryGroup E ι) M}
    (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (g) (x y : (offFixed ρ hw K).toSubmodule) :
    ⟪(offFixed ρ hw K).toRepresentation g x, (offFixed ρ hw K).toRepresentation g y⟫_ℂ =
      ⟪x, y⟫_ℂ := by
  simpa using hρ (ofSplitPlace E ι w hw g) x y

/-- **Traces at level `K` from traces at the level cut at `w`.** Let `w` be a split place, `n ≥ 2`,
and `K` a subgroup of `G_f` that contains `ι_w(GL_n(𝒪_w))` and whose elements have component at `w`
in `GL_n(𝒪_w)`. Let `J` be the stabiliser of the line of the `i`-th coordinate vector modulo `w`,
`K' = {k ∈ K | k_w ∈ J}`, and `r` representatives of the left cosets of `J` in
`J diag(1, …, π, …, 1) J`, with a uniformizer `π` in position `i`. Let `ρ`, `ρ'` be unitary
representations of `G_f` whose spaces of `K'`-fixed vectors are finite-dimensional. Let `a` be an
element of the universal level algebra of `K` supported on elements with component at `w` in
`GL_n(𝒪_w)`, and let `a'` be `a` with the components at `w` and its conjugate removed.

If for all `l, m ≥ 1` the element `ι_w(∑ c, r c) ^ m * a' ^ l` has the same trace on the `K'`-fixed
vectors of `ρ` and of `ρ'`, then `a` has the same trace on the `K`-fixed vectors of `ρ` and of `ρ'`.
The operators `S`, `S'`, `T`, `T'` are those by which these elements act. -/
theorem trace_eq_of_trace_cut_eq (hw : w.conjPlace ≠ w)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    {a : ℂ[finiteAdelicUnitaryGroup E ι]}
    (ha : a ∈ K.toSubmonoid.universalLevelAlgebra ℂ)
    (hK : ∀ x ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι,
      ofSplitPlace E ι w hw x ∈ K)
    (hK' : ∀ k ∈ K, proj E ι w k ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι)
    (hn : 2 ≤ Fintype.card ι) {i : ι} {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ)
    {π : (w.adicCompletion E)ˣ} (hπ : (ϖ : w.adicCompletion E) = π)
    {κ : Type*} [Fintype κ] {r : κ → GL ι (w.adicCompletion E)}
    (hr : Subgroup.IsCosetSystem
      (lineParahoric (w.adicCompletionIntegers E) (w.adicCompletion E) i)
      (lineParahoric (w.adicCompletionIntegers E) (w.adicCompletion E) i)
      (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) r)
    {ρ : Representation ℂ (finiteAdelicUnitaryGroup E ι) M}
    {ρ' : Representation ℂ (finiteAdelicUnitaryGroup E ι) M'}
    (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (hρ' : ∀ g x y, ⟪ρ' g x, ρ' g y⟫_ℂ = ⟪x, y⟫_ℂ)
    {K' : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK'_eq : K' = K ⊓ (lineParahoric (w.adicCompletionIntegers E)
      (w.adicCompletion E) i).comap (proj E ι w))
    [FiniteDimensional ℂ (invariants (ρ.comp K'.subtype))]
    [FiniteDimensional ℂ (invariants (ρ'.comp K'.subtype))]
    (ha' : ∀ b ∈ a.coeff.support,
      proj E ι w b ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι)
    (htrace : ∀ l m : ℕ, 0 < l → 0 < m →
      ∀ (S : Module.End ℂ (invariants (ρ.comp K'.subtype)))
        (S' : Module.End ℂ (invariants (ρ'.comp K'.subtype))),
        let b := mapDomain (ofSplitPlace E ι w hw) ((∑ c, single (r c) (1 : ℂ)) ^ m) *
          mapDomain (cut E ι {w, w.conjPlace}ᶜ (preimage_conjPlace_compl_pair w)) (a ^ l)
        (∀ y, (S y : M) = ρ.asAlgebraHom b y) → (∀ y, (S' y : M') = ρ'.asAlgebraHom b y) →
          LinearMap.trace ℂ _ S = LinearMap.trace ℂ _ S')
    {T : Module.End ℂ (invariants (ρ.comp K.subtype))}
    {T' : Module.End ℂ (invariants (ρ'.comp K.subtype))}
    (hT : ∀ y, (T y : M) = ρ.asAlgebraHom a y) (hT' : ∀ y, (T' y : M') = ρ'.asAlgebraHom a y) :
    LinearMap.trace ℂ _ T = LinearMap.trace ℂ _ T' := by
  subst hK'_eq
  have hJ : lineParahoric (w.adicCompletionIntegers E) (w.adicCompletion E) i ≤
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι := by
    rw [lineParahoric_def]
    exact Subgroup.map_le_range _ _
  have := (offFixedEquiv ρ hw hK hK' hJ rfl).symm.finiteDimensional
  have := (offFixedEquiv ρ' hw hK hK' hJ rfl).symm.finiteDimensional
  obtain ⟨A, U, A₁, A₀, hA, hU, hA₁, hA₀, hAT, h_op⟩ :=
    exists_local_operators ρ hw hK hK' hJ hr ha ha'
  obtain ⟨A', U', A₁', A₀', hA', hU', hA₁', hA₀', hAT', h_op'⟩ :=
    exists_local_operators ρ' hw hK hK' hJ hr ha ha'
  rw [← hAT T hT, ← hAT' T' hT']
  refine trace_integralGL_eq_of_trace_lineParahoric_eq hϖ hπ hn (inner_offFixed hw hρ)
    (inner_offFixed hw hρ')
    hU hU' hA hA' hA₁ hA₁' hA₀ hA₀' fun l m hl hm ↦ ?_
  obtain ⟨S, hS, h_tr⟩ := h_op l m
  obtain ⟨S', hS', h_tr'⟩ := h_op' l m
  rw [h_tr, h_tr']
  exact htrace l m hl hm S S' hS hS'

end TauCeti.finiteAdelicUnitaryGroup
