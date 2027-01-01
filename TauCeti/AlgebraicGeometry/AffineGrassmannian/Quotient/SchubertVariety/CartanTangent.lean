/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RepresentationBound.FinkelbergMirkovic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Subfunctor.CartanDirection
public import TauCeti.LinearAlgebra.RootSystem.ModPAbelian.TestWeight
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Centralizer
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RepresentationBound.CartanTangent
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.SchubertVariety.Order

/-!
# Cartan tangent vectors of affine Schubert varieties

Let `G = Spec H` be a connected affine group of finite type over a field `k`, let `T` be a split
maximal torus with root datum `P` and root groups `x_i`, and let `𝔤_1` be the weight space of weight
`1` of the adjoint action of `T` on `Lie G`, which is `Lie T`. Let `μ` be a mod-`p` abelian
coweight, let `lam ≤ μ` be a dominant coweight, and let a family of minuscule test weights be given.
Let `S_μ` be the affine Schubert variety of `μ`, the closure
`TauCeti.HopfAlgebra.positiveLoopOrbitClosure` of the orbit of `t^μ` in the loop Grassmannian. This
file determines the Cartan part of the tangent space of `S_μ` at `t^lam`, that is, its part in
`t⁻¹k[t⁻¹] ⊗ 𝔤_1`. It is the submodule `C^cur_{lam,μ}`
(`TauCeti.SplitMaximalTorus.cartanCurveTangentSpan`) spanned by the vectors `t⁻ⁿ H_i` for the simple
roots `α_i` and `1 ≤ n ≤ k_{-α_i}`. Here `H_i` is the coroot vector and `k_{-α_i}` is the largest
`n` for which `lam + n α_i^∨` lies in the saturated set of `μ`. The same holds for every closed
subfunctor between `S_μ` and the Finkelberg–Mirković bound of `μ`.

* *Lower bound.* The submodule `C^cur_{lam,μ}` is contained in the span of the derivatives of formal
  curves in `S_μ`, by conjugation of affine root curves
  (`RootGroups.cartanCurveTangentSpan_le_loopGrassmannianCurveTangentSpan`).
  This needs no test weights, and `μ` is arbitrary.
* *Upper bound.* `S_μ` lies in the Finkelberg–Mirković bound. The conditions of this bound for the
  modules `∇(ω_j)` of the test weights and for the characters orthogonal to all coroots show that
  the coefficient of `t⁻ⁿ` in a Cartan tangent vector is a combination of the `H_i` with
  `n ≤ k_{-α_i}` (`exists_mapValueLinear_coeff_eq_corootTangent_of_mem_finkelbergMirkovicBound`).
  The root datum enters through the equality of the Cartan bound with a minimum of root bounds
  (`Base.ModPAbelianLabelling.IsMinusculeTestFamily.isLeast_image_rootTangentBound`).

In a block of type `D^ℍ` it is required that the characteristic of `k` is not `2` and that `lam`
vanishes at one of the two simple roots at the fork. There is no condition on the characteristic for
the other types. The test weights are characters of `T`. Their existence implies that all
fundamental weights are characters of `T`
(`Base.ModPAbelianLabelling.IsMinusculeTestFamily.pi_coroot'_surjective`), so the derived group of
`G` is simply connected. Groups without this property are not treated here.

The submodule `TauCeti.HopfAlgebra.loopGrassmannianTangentVectors` contains, besides the tangent
space, the vectors in `Ad(t^lam) Lie(G)(k⟦t⟧)`, whose deformations are constant. So the results are
stated in two forms: in `k⸨t⸩ ⊗ 𝔤_1` the tangent vectors are `C^cur_{lam,μ} + k⟦t⟧ ⊗ 𝔤_1`, and in
`t⁻¹k[t⁻¹] ⊗ 𝔤_1` they are `C^cur_{lam,μ}`.

## Main results

All names are in the namespace `TauCeti.SplitMaximalTorus.RootGroups`.

* `cartanCurveTangentSpan_sup_tangentTensor_le_loopGrassmannianCurveTangentSpan`: the lower bound.
* `mem_cartanCurveTangentSpan_sup_tangentTensor_of_mem_finkelbergMirkovicBound`: the upper bound.
* `loopGrassmannianTangentVectors_inf_tangentTensor_one` and
  `loopGrassmannianCurveTangentSpan_inf_tangentTensor_one`: the Cartan parts of the tangent vectors
  and of the span of the derivatives of curves are equal to `C^cur_{lam,μ} + k⟦t⟧ ⊗ 𝔤_1`, for every
  subfunctor between the affine Schubert variety and the Finkelberg–Mirković bound.
* `loopGrassmannianTangentVectors_inf_tangentTensor_principalPartSubmodule` and
  `loopGrassmannianCurveTangentSpan_inf_tangentTensor_principalPartSubmodule`: the Cartan parts of
  the tangent space and of the curve span in it are equal to `C^cur_{lam,μ}`.
* `loopGrassmannianTangentVectors_positiveLoopOrbitClosure_inf_tangentTensor_one` and
  `loopGrassmannianCurveTangentSpan_positiveLoopOrbitClosure_inf_tangentTensor_one`: the first form
  for the affine Schubert variety.
* `loopGrassmannianTangentVectors_positiveLoopOrbitClosure_inf_tangentTensor_principalPartSubmodule`,
  `loopGrassmannianCurveTangentSpan_positiveLoopOrbitClosure_inf_tangentTensor_principalPartSubmodule`:
  the second form for the affine Schubert variety.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §4.3, in particular Theorem 4.3.2 and Proposition
  4.3.4.
-/

public section

open CategoryTheory Opposite Derivation RootPairing TauCeti.Bialgebra TauCeti.Cocharacter
  TauCeti.DiagonalizableGroup TauCeti.FunctorOfPoints TauCeti.HopfAlgebra TauCeti.LaurentSeries
open scoped DualNumber LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

/-! ### The lower bound -/

section Lower

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Module.Projective k (CotangentSpace k H)] {r : ℕ} {ι : Type v} [Finite ι]
  {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)
  [Module.Projective k (positiveLoopHopfAlgebra k H)] {b : P.Base} {μ lam : Y}
  (hlam : lam ∈ dominantChamber P.flip b.flip) (hle : P.flip.rootLE b.flip lam μ)
  {Z : Subfunctor (loopGrassmannian k H).obj}
  (hZ : positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)) ≤ Z)

include D hlam hle hZ

/-- **The lower bound on the Cartan part of the curve span.** Let `lam ≤ μ` be dominant, and let the
subfunctor `Z` contain the affine Schubert variety of `μ`. Then the span of the derivatives of
formal curves in `Z` through `t^lam` contains `C^cur_{lam,μ}` and `k⟦t⟧ ⊗ 𝔤_1`. The coweight `μ` is
arbitrary. Over a field the condition on the coordinate ring of `L⁺G` holds automatically. -/
theorem cartanCurveTangentSpan_sup_tangentTensor_le_loopGrassmannianCurveTangentSpan :
    T.cartanCurveTangentSpan b μ lam ⊔
        tangentTensor (lattice k k 0) (adjointWeightSpace T.coordinateMap.hom 1) ≤
      loopGrassmannianCurveTangentSpan Z
        (loopGrassmannianClass (loopPoint k (T.cocharacter P lam))) := by
  have hy : lam ∈ P.flip.saturatedSet b.flip μ :=
    (mem_saturatedSet_iff_rootLE_of_mem_dominantChamber hlam).mpr hle
  refine sup_le ((D.cartanCurveTangentSpan_le_loopGrassmannianCurveTangentSpan
    (fun _ _ ↦ isConstantLoopStable_positiveLoopOrbitClosure _ _)
    (fun _ _ _ ↦ D.range_affineRootCurve_le_positiveLoopOrbitClosure hy)
    (fun _ _ _ ↦ D.range_affineRootCurve_le_positiveLoopOrbitClosure hy) hlam).trans
      (loopGrassmannianCurveTangentSpan_mono hZ _)) ?_
  -- The loop `t^lam` is the image of a loop in `T`, which acts trivially on `k⟦t⟧ ⊗ 𝔤_1`.
  refine le_trans ?_ (adTangentValuedIn_lattice_le_loopGrassmannianCurveTangentSpan <| hZ _ <|
    D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_of_rootLE hlam hle _
      (loopGrassmannianClass_mem_positiveLoopOrbitClosure _))
  rw [T.cocharacter_def, ← BialgHom.mapDomain_loopPoint_cocharacter_id]
  exact tangentTensor_adjointWeightSpace_one_le_adTangentValuedIn_mapDomain _ _ _

end Lower

/-! ### Cartan tangent equality

In this section `L` is a labelling of the simple roots by mod-`p` abelian types and `ω` is a family
of minuscule test weights for `L` among the characters of `T` (`hω`). The coweight `μ` is mod-`p`
abelian (`hμ`), and `lam` is a dominant coweight with `lam ≤ μ` (`hlam`, `hle`). In every block of
type `D^ℍ`, `2 ≠ 0` in `k` and `lam` vanishes at one of the two simple roots at the fork (`hD`).
These are called the standing hypotheses in the docstrings.

The results are proved first for a subfunctor `Z` between the affine Schubert variety and the
Finkelberg–Mirković bound of `μ` for a cocharacter `ψ` which is positive on the simple roots, and
then stated for the affine Schubert variety, where no `ψ` is needed. -/

section Equality

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]
  {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)
  {b : P.Base} {κ : Type*} {L : b.ModPAbelianLabelling κ}
  {ω : b.support → ULift.{u} (Fin r) →₀ ℤ} (hω : L.IsMinusculeTestFamily ω) {μ lam : Y}
  (hμ : μ ∈ L.modPAbelianCoweights) (hlam : lam ∈ dominantChamber P.flip b.flip)
  (hle : P.flip.rootLE b.flip lam μ)
  (hD : ∀ j n, L.type j = .DH n → (2 : k) ≠ 0 ∧
    ∃ i : Fin (L.type j).dynkinType.rank, (i : ℕ) < 2 ∧ P.root' (L.node.symm ⟨j, i⟩) lam = 0)

include D hω hμ hlam hle hD

omit [ConnectedSpace (PrimeSpectrum H)] D hω hμ hlam hle hD in
/-- If the part of `W` in `k⸨t⸩ ⊗ 𝔤_1` is `C^cur_{lam,μ} + k⟦t⟧ ⊗ 𝔤_1`, then its part in
`t⁻¹k[t⁻¹] ⊗ 𝔤_1` is `C^cur_{lam,μ}`. -/
private theorem inf_tangentTensor_principalPartSubmodule_eq_cartanCurveTangentSpan
    {W : Submodule k (Derivation k H (CounitAlgebra k H k⸨X⸩))}
    (h : W ⊓ tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom 1) =
      T.cartanCurveTangentSpan b μ lam ⊔
        tangentTensor (lattice k k 0) (adjointWeightSpace T.coordinateMap.hom 1)) :
    W ⊓ tangentTensor (principalPartSubmodule k k 0) (adjointWeightSpace T.coordinateMap.hom 1) =
      T.cartanCurveTangentSpan b μ lam := by
  rw [← inf_eq_right.mpr (tangentTensor_mono le_top le_rfl), ← inf_assoc, h,
    cartanCurveTangentSpan_sup_tangentTensor_inf_tangentTensor_principalPartSubmodule]

omit [ConnectedSpace (PrimeSpectrum H)] hω hμ hD in
/-- If the part in `k⸨t⸩ ⊗ 𝔤_1` of the tangent vectors at `t^lam` of a closed subfunctor `F` is
`C^cur_{lam,μ} + k⟦t⟧ ⊗ 𝔤_1`, then so is the part of the span of the derivatives of formal curves in
every subfunctor `Z` of `F` which contains the affine Schubert variety of `μ`. -/
private theorem loopGrassmannianCurveTangentSpan_inf_tangentTensor_one_of_le
    {Z F : Subfunctor (loopGrassmannian k H).obj}
    (hZ : positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)) ≤ Z) (hZF : Z ≤ F)
    (hF : IsClosedSubfunctor F)
    (hz : loopGrassmannianClass (loopPoint k (T.cocharacter P lam)) ∈ F.obj (op (op (.of k k))))
    (h : loopGrassmannianTangentVectors hF hz ⊓
        tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom 1) =
      T.cartanCurveTangentSpan b μ lam ⊔
        tangentTensor (lattice k k 0) (adjointWeightSpace T.coordinateMap.hom 1)) :
    loopGrassmannianCurveTangentSpan Z
        (loopGrassmannianClass (loopPoint k (T.cocharacter P lam))) ⊓
        tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom 1) =
      T.cartanCurveTangentSpan b μ lam ⊔
        tangentTensor (lattice k k 0) (adjointWeightSpace T.coordinateMap.hom 1) := by
  have := D.finite_index
  refine le_antisymm (h ▸ inf_le_inf_right _ ?_) (le_inf
    (D.cartanCurveTangentSpan_sup_tangentTensor_le_loopGrassmannianCurveTangentSpan hlam hle hZ)
    (h ▸ inf_le_right))
  exact (loopGrassmannianCurveTangentSpan_mono hZF _).trans
    (loopGrassmannianCurveTangentSpan_le_loopGrassmannianTangentVectors hF hz)

section Bound

variable [Finite ι] [P.IsReduced] {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
  (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ)

include hψ

/-- **The upper bound on Cartan tangent vectors.** Under the standing hypotheses of this section,
let `ψ` be positive on the simple roots, and let `x` be a tangent vector in `k⸨t⸩ ⊗ 𝔤_1`. If the
deformation `(1 + ε x) t^lam` of `t^lam` satisfies the Finkelberg–Mirković bound of `μ`, then `x`
lies in `C^cur_{lam,μ} + k⟦t⟧ ⊗ 𝔤_1`. -/
theorem mem_cartanCurveTangentSpan_sup_tangentTensor_of_mem_finkelbergMirkovicBound
    {x : Derivation k H (CounitAlgebra k H k⸨X⸩)}
    (hx : x ∈ tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom 1))
    (h : loopGrassmannianDeformation (loopGrassmannianClass (loopPoint k (T.cocharacter P lam))) x ∈
      (finkelbergMirkovicBound b T.coordinateMap.hom ψ μ).obj (op (op (.of k k[ε])))) :
    x ∈ T.cartanCurveTangentSpan b μ lam ⊔
      tangentTensor (lattice k k 0) (adjointWeightSpace T.coordinateMap.hom 1) := by
  have := D.algebraSmooth
  obtain ⟨d, -, rfl⟩ := D.mem_tangentTensor_adjointWeightSpace_one_iff.mp hx
  -- Split `d` into a regular part `d₀` and a polar part `d₁`.
  have hd : d ∈ tangentValuedIn k _ (lattice k k 0) ⊔
      tangentValuedIn k _ (principalPartSubmodule k k 0) := by
    rw [(isCompl_tangentValuedIn (isCompl_lattice_principalPartSubmodule 0)).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨d₀, hd₀, d₁, hd₁, rfl⟩ := Submodule.mem_sup.mp hd
  rw [map_add, add_comm]
  refine Submodule.add_mem_sup (mem_cartanCurveTangentSpan_iff.mpr fun m ↦ ?_)
    (D.mem_tangentTensor_adjointWeightSpace_one_iff.mpr ⟨d₀, hd₀, rfl⟩)
  have hzero {V : Submodule k k⸨X⸩} {d : Derivation k _ (CounitAlgebra k _ k⸨X⸩)}
      (hd : d ∈ tangentValuedIn k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) V)
      (hV : ∀ f ∈ V, f.coeff m = 0) : mapValueLinear (HahnSeries.coeff.linearMap m) d = 0 := by
    simpa using mapValueLinear_mem_tangentValuedIn (W := ⊥) (fun f hf ↦ by simpa using hV f hf) hd
  rw [mapValueLinear_derivationComp]
  obtain hm | hm := le_or_gt 0 m
  · rw [hzero hd₁ fun f hf ↦ coeff_eq_zero_of_mem_principalPartSubmodule hf hm, map_zero]
    exact zero_mem _
  · rw [T.cocharacter_def, ← P.coweightCocharacter_eq_toLinearMap] at h
    have hlevi := D.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal
      (P.pairing_ofAdd_root_ne_zero_of_forall_mem_support hψ)
    obtain ⟨c, hc, hck⟩ :=
      exists_mapValueLinear_coeff_eq_corootTangent_of_mem_finkelbergMirkovicBound
        (M := ULift.{u} (Fin r) →₀ ℤ) (P := P) (hπ := T.surjective)
        (fun _ hα ↦ (D.nontrivialAdjointWeights_subset_range_root hα).imp fun _ ↦ Eq.symm) hψ
        (fun a ha ↦ hlevi ▸ (T.mem_definingIdeal a).mpr ha)
        (fun i _ ↦ D.exists_mem_weylGroup_reflection i) h hω hμ hlam hle hD hm
    rw [map_add, hzero hd₀ fun f hf ↦ mem_lattice_iff.mp hf m hm, zero_add] at hc
    rw [hc, T.derivationComp_corootTangent]
    refine sum_mem fun i _ ↦ ?_
    by_cases hi : c i = 0
    · rw [hi, zero_smul]
      exact zero_mem _
    · rw [Algebra.ofId_self, mapValue_id]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ⟨i.property, hm, hck i hi⟩, rfl⟩)

section Between

variable {Z : Subfunctor (loopGrassmannian k H).obj}
  (hZ : positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)) ≤ Z)
  (hZμ : Z ≤ finkelbergMirkovicBound b T.coordinateMap.hom ψ μ)

include hZ hZμ

/-- **Cartan tangent equality at `t^lam`.** Under the standing hypotheses of this section, let `ψ`
be positive on the simple roots, and let the closed subfunctor `Z` contain the affine Schubert
variety of `μ` and lie in the Finkelberg–Mirković bound of `μ`. The vectors in `k⸨t⸩ ⊗ 𝔤_1` which
are tangent to `Z` at `t^lam` form the submodule `C^cur_{lam,μ} + k⟦t⟧ ⊗ 𝔤_1`, which does not depend
on `Z`. -/
theorem loopGrassmannianTangentVectors_inf_tangentTensor_one (hZc : IsClosedSubfunctor Z)
    (hz : loopGrassmannianClass (loopPoint k (T.cocharacter P lam)) ∈
      Z.obj (op (op (.of k k)))) :
    loopGrassmannianTangentVectors hZc hz ⊓
        tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom 1) =
      T.cartanCurveTangentSpan b μ lam ⊔
        tangentTensor (lattice k k 0) (adjointWeightSpace T.coordinateMap.hom 1) :=
  le_antisymm
    (fun _ hx ↦ D.mem_cartanCurveTangentSpan_sup_tangentTensor_of_mem_finkelbergMirkovicBound
      hω hμ hlam hle hD hψ hx.2 (hZμ _ (mem_loopGrassmannianTangentVectors_iff.mp hx.1)))
    (le_inf
      ((D.cartanCurveTangentSpan_sup_tangentTensor_le_loopGrassmannianCurveTangentSpan hlam hle
        hZ).trans (loopGrassmannianCurveTangentSpan_le_loopGrassmannianTangentVectors hZc hz))
      (sup_le (cartanCurveTangentSpan_le_tangentTensor.trans (tangentTensor_mono le_top le_rfl))
        (tangentTensor_mono le_top le_rfl)))

/-- **The Cartan tangent vectors are spanned by curves.** Under the standing hypotheses of this
section, let `ψ` be positive on the simple roots, and let the subfunctor `Z` contain the affine
Schubert variety of `μ` and lie in the Finkelberg–Mirković bound of `μ`. The part in `k⸨t⸩ ⊗ 𝔤_1` of
the span of the derivatives of formal curves in `Z` through `t^lam` is `C^cur_{lam,μ} + k⟦t⟧ ⊗ 𝔤_1`.
If `Z` is closed, this is the Cartan part of the tangent vectors, by
`loopGrassmannianTangentVectors_inf_tangentTensor_one`. -/
theorem loopGrassmannianCurveTangentSpan_inf_tangentTensor_one :
    loopGrassmannianCurveTangentSpan Z
        (loopGrassmannianClass (loopPoint k (T.cocharacter P lam))) ⊓
        tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom 1) =
      T.cartanCurveTangentSpan b μ lam ⊔
        tangentTensor (lattice k k 0) (adjointWeightSpace T.coordinateMap.hom 1) := by
  have hF := isClosedSubfunctor_finkelbergMirkovicBound b T.coordinateMap.hom ψ μ
  have hz := hZμ _ <| hZ _ <| D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_of_rootLE hlam hle
    _ (loopGrassmannianClass_mem_positiveLoopOrbitClosure _)
  -- The derivatives of curves in `Z` are tangent to the Finkelberg–Mirković bound, which is closed.
  exact D.loopGrassmannianCurveTangentSpan_inf_tangentTensor_one_of_le hlam hle hZ hZμ hF hz <|
    D.loopGrassmannianTangentVectors_inf_tangentTensor_one hω hμ hlam hle hD hψ (hZ.trans hZμ)
      le_rfl hF hz

/-- **The Cartan part of the tangent space at `t^lam` is `C^cur_{lam,μ}`.** Under the standing
hypotheses of this section, let `ψ` be positive on the simple roots, and let the closed subfunctor
`Z` contain the affine Schubert variety of `μ` and lie in the Finkelberg–Mirković bound of `μ`. The
vectors in `t⁻¹k[t⁻¹] ⊗ 𝔤_1` which are tangent to `Z` at `t^lam` form the submodule `C^cur_{lam,μ}`.
-/
theorem loopGrassmannianTangentVectors_inf_tangentTensor_principalPartSubmodule
    (hZc : IsClosedSubfunctor Z)
    (hz : loopGrassmannianClass (loopPoint k (T.cocharacter P lam)) ∈
      Z.obj (op (op (.of k k)))) :
    loopGrassmannianTangentVectors hZc hz ⊓ tangentTensor (principalPartSubmodule k k 0)
        (adjointWeightSpace T.coordinateMap.hom 1) = T.cartanCurveTangentSpan b μ lam :=
  inf_tangentTensor_principalPartSubmodule_eq_cartanCurveTangentSpan <|
    D.loopGrassmannianTangentVectors_inf_tangentTensor_one hω hμ hlam hle hD hψ hZ hZμ hZc hz

/-- **The Cartan part of the curve span at `t^lam` is `C^cur_{lam,μ}`.** Under the standing
hypotheses of this section, let `ψ` be positive on the simple roots, and let the subfunctor `Z`
contain the affine Schubert variety of `μ` and lie in the Finkelberg–Mirković bound of `μ`. The part
in `t⁻¹k[t⁻¹] ⊗ 𝔤_1` of the span of the derivatives of formal curves in `Z` through `t^lam` is
`C^cur_{lam,μ}`. -/
theorem loopGrassmannianCurveTangentSpan_inf_tangentTensor_principalPartSubmodule :
    loopGrassmannianCurveTangentSpan Z
        (loopGrassmannianClass (loopPoint k (T.cocharacter P lam))) ⊓
      tangentTensor (principalPartSubmodule k k 0)
        (adjointWeightSpace T.coordinateMap.hom 1) = T.cartanCurveTangentSpan b μ lam :=
  inf_tangentTensor_principalPartSubmodule_eq_cartanCurveTangentSpan <|
    D.loopGrassmannianCurveTangentSpan_inf_tangentTensor_one hω hμ hlam hle hD hψ hZ hZμ

end Between

end Bound

section Schubert

/-- **The Cartan tangent vectors of the Finkelberg–Mirković bound at `t^lam`.** Under the standing
hypotheses of this section, let `ψ` be positive on the simple roots. The vectors in `k⸨t⸩ ⊗ 𝔤_1`
which are tangent to the Finkelberg–Mirković bound of `μ` at `t^lam` form the submodule
`C^cur_{lam,μ} + k⟦t⟧ ⊗ 𝔤_1`, as for the affine Schubert variety of `μ`. -/
theorem loopGrassmannianTangentVectors_finkelbergMirkovicBound_inf_tangentTensor_one [Finite ι]
    [P.IsReduced] {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ)
    (hz : loopGrassmannianClass (loopPoint k (T.cocharacter P lam)) ∈
      (finkelbergMirkovicBound b T.coordinateMap.hom ψ μ).obj (op (op (.of k k)))) :
    loopGrassmannianTangentVectors (isClosedSubfunctor_finkelbergMirkovicBound _ _ _ _) hz ⊓
        tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom 1) =
      T.cartanCurveTangentSpan b μ lam ⊔
        tangentTensor (lattice k k 0) (adjointWeightSpace T.coordinateMap.hom 1) :=
  D.loopGrassmannianTangentVectors_inf_tangentTensor_one hω hμ hlam hle hD hψ
    (D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_finkelbergMirkovicBound hψ
      (Base.ModPAbelianLabelling.mem_dominantChamber_of_mem_modPAbelianCoweights hμ)) le_rfl _ hz

/-- **The Cartan tangent vectors of the affine Schubert variety.** Under the standing hypotheses of
this section, the vectors in `k⸨t⸩ ⊗ 𝔤_1` which are tangent to the affine Schubert variety of `μ` at
`t^lam` form the submodule `C^cur_{lam,μ} + k⟦t⟧ ⊗ 𝔤_1`. -/
theorem loopGrassmannianTangentVectors_positiveLoopOrbitClosure_inf_tangentTensor_one
    (hz : loopGrassmannianClass (loopPoint k (T.cocharacter P lam)) ∈
      (positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ))).obj (op (op (.of k k)))) :
    loopGrassmannianTangentVectors (isClosedSubfunctor_positiveLoopOrbitClosure _) hz ⊓
        tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom 1) =
      T.cartanCurveTangentSpan b μ lam ⊔
        tangentTensor (lattice k k 0) (adjointWeightSpace T.coordinateMap.hom 1) := by
  obtain ⟨_, _, ψ, hψ, h⟩ :=
    D.exists_positiveLoopOrbitClosure_loopPoint_cocharacter_le_finkelbergMirkovicBound
      (Base.ModPAbelianLabelling.mem_dominantChamber_of_mem_modPAbelianCoweights hμ)
  exact D.loopGrassmannianTangentVectors_inf_tangentTensor_one hω hμ hlam hle hD hψ le_rfl h _ hz

/-- **The Cartan tangent vectors of the affine Schubert variety are spanned by curves.** Under the
standing hypotheses of this section, the part in `k⸨t⸩ ⊗ 𝔤_1` of the span of the derivatives of
formal curves in the affine Schubert variety of `μ` through `t^lam` is `C^cur_{lam,μ} + k⟦t⟧ ⊗ 𝔤_1`.
This is the Cartan part of the tangent vectors, by
`loopGrassmannianTangentVectors_positiveLoopOrbitClosure_inf_tangentTensor_one`. -/
theorem loopGrassmannianCurveTangentSpan_positiveLoopOrbitClosure_inf_tangentTensor_one :
    loopGrassmannianCurveTangentSpan (positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)))
        (loopGrassmannianClass (loopPoint k (T.cocharacter P lam))) ⊓
        tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom 1) =
      T.cartanCurveTangentSpan b μ lam ⊔
        tangentTensor (lattice k k 0) (adjointWeightSpace T.coordinateMap.hom 1) := by
  have := D.finite_index
  have hz := D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_of_rootLE hlam hle _
    (loopGrassmannianClass_mem_positiveLoopOrbitClosure _)
  exact D.loopGrassmannianCurveTangentSpan_inf_tangentTensor_one_of_le hlam hle le_rfl le_rfl
    (isClosedSubfunctor_positiveLoopOrbitClosure _) hz <|
      D.loopGrassmannianTangentVectors_positiveLoopOrbitClosure_inf_tangentTensor_one hω hμ hlam hle
        hD hz

/-- **The Cartan part of the tangent space of the affine Schubert variety at `t^lam` is
`C^cur_{lam,μ}`.** Under the standing hypotheses of this section, the vectors in `t⁻¹k[t⁻¹] ⊗ 𝔤_1`
which are tangent to the affine Schubert variety of `μ` at `t^lam` form the submodule spanned by
`t⁻ⁿ H_i` for the simple roots `α_i` and `1 ≤ n ≤ k_{-α_i}`. -/
theorem
  loopGrassmannianTangentVectors_positiveLoopOrbitClosure_inf_tangentTensor_principalPartSubmodule
    (hz : loopGrassmannianClass (loopPoint k (T.cocharacter P lam)) ∈
      (positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ))).obj (op (op (.of k k)))) :
    loopGrassmannianTangentVectors (isClosedSubfunctor_positiveLoopOrbitClosure _) hz ⊓
      tangentTensor (principalPartSubmodule k k 0) (adjointWeightSpace T.coordinateMap.hom 1) =
        T.cartanCurveTangentSpan b μ lam :=
  inf_tangentTensor_principalPartSubmodule_eq_cartanCurveTangentSpan <|
    D.loopGrassmannianTangentVectors_positiveLoopOrbitClosure_inf_tangentTensor_one hω hμ hlam hle
      hD hz

/-- **The Cartan part of the curve span of the affine Schubert variety at `t^lam` is
`C^cur_{lam,μ}`.** Under the standing hypotheses of this section, the part in `t⁻¹k[t⁻¹] ⊗ 𝔤_1` of
the span of the derivatives of formal curves in the affine Schubert variety of `μ` through `t^lam`
is the Cartan part of the tangent space. -/
theorem
  loopGrassmannianCurveTangentSpan_positiveLoopOrbitClosure_inf_tangentTensor_principalPartSubmodule
    :
    loopGrassmannianCurveTangentSpan (positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)))
        (loopGrassmannianClass (loopPoint k (T.cocharacter P lam))) ⊓
      tangentTensor (principalPartSubmodule k k 0) (adjointWeightSpace T.coordinateMap.hom 1) =
        T.cartanCurveTangentSpan b μ lam :=
  inf_tangentTensor_principalPartSubmodule_eq_cartanCurveTangentSpan <|
    D.loopGrassmannianCurveTangentSpan_positiveLoopOrbitClosure_inf_tangentTensor_one hω hμ hlam hle
      hD

end Schubert

end Equality

end TauCeti.SplitMaximalTorus.RootGroups
