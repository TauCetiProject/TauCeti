/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.Sternberg
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace
public import TauCeti.Topology.Algebra.GroupAction.Quotient

import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Manifold.GroupAction.Orbit
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Naturality

/-!
# The reduced space of cotangent reduction at an arbitrary value

Let a Lie group `G` act smoothly, freely and properly on a manifold `Q`, with orbit projection
`ρ : Q → Q ⧸ G` and cotangent moment map `⟨μ(q, p), ξ⟩ = p(ξ_Q(q))`
(`TauCeti.CotangentBundle.momentMap`), and let `c ∈ 𝔤*` be any value, with coadjoint stabilizer
`G_c` and orbit projection `ρ_c : Q → Q ⧸ G_c`. When `c` is fixed by the coadjoint action, magnetic
cotangent reduction identifies the reduced space `μ⁻¹(c) / G_c` with `T*(Q ⧸ G)`
(`TauCeti.CotangentBundle.magneticReducedSpaceDiffeomorph`). For a general value, the orbit space
`Q ⧸ G_c` fibres over `Q ⧸ G` by the projection `σ : Q ⧸ G_c → Q ⧸ G`, `[q] ↦ [q]`
(`Subgroup.orbitRelQuotientContinuousMap`), with fibre the coadjoint orbit of `c`: it is the orbit
bundle `Q ×_G O_c`, by the diffeomorphism `Q ×_G (G ⧸ G_c) ≃ Q ⧸ G_c`, `[q, g G_c] ↦ [g⁻¹ • q]`,
over `Q ⧸ G` (`Subgroup.balancedProductQuotientDiffeomorph`). This file identifies the reduced
space with the pullback

`σ^* T*(Q ⧸ G) = T*(Q ⧸ G) ×_{Q ⧸ G} Q ⧸ G_c`

of the cotangent bundle of `Q ⧸ G` to the orbit bundle, a smooth vector bundle over `Q ⧸ G_c`
(`Bundle.Pullback.contMDiffVectorBundle`), carrying the Sternberg form.

* **The map.** Fix a `G_c`-invariant one-form `α` on `Q` with `α(ξ_Q) = -c(ξ)`, such as `⟨c, A⟩`
  for a principal connection `A`. A covector `p` at `q` goes to the point of `σ^* T*(Q ⧸ G)` over
  `ρ_c q` given by the unique covector `p'` at `ρ q` with `p + α_q = p' ∘ dρ_q`
  (`TauCeti.CotangentBundle.pullbackFibrationReductionMap`). Followed by the canonical map
  `Bundle.Pullback.lift σ` to `T*(Q ⧸ G)` and the projection to `Q ⧸ G_c`, it is the fibration
  reduction map `TauCeti.CotangentBundle.fibrationReductionMap` into the product
  (`TauCeti.CotangentBundle.lift_pullbackFibrationReductionMap`), and a point of `σ^* T*(Q ⧸ G)`
  is determined by these two images
  (`TauCeti.CotangentBundle.pullbackFibrationReductionMap_eq_pullbackFibrationReductionMap_iff`).
  So the map
  carries the level `μ⁻¹(c)` onto `σ^* T*(Q ⧸ G)`
  (`TauCeti.CotangentBundle.image_pullbackFibrationReductionMap_preimage_momentMap`), with the
  `G_c`-orbits as fibres, and it is smooth along smooth families in the level
  (`TauCeti.CotangentBundle.contMDiff_pullbackFibrationReductionMap_comp`).
* **The form.** Let `β_c` be the two-form on `Q ⧸ G_c` with `ρ_c^* β_c = dα`. The *Sternberg form*
  on `σ^* T*(Q ⧸ G)` is the restriction of `pr₁^* ω - pr₂^* β_c`, its pullback along
  `w ↦ (Bundle.Pullback.lift σ w, π w)` into `T*(Q ⧸ G) × Q ⧸ G_c`. Along the level, the map pulls
  it back to the canonical symplectic form of `T*Q`
  (`TauCeti.CotangentBundle.mpullback_pullbackFibrationReductionMap_comp_prod_symplecticForm`).
* **The reduced space.** The reduced form is nondegenerate, and both sides have dimension
  `2 dim Q - dim G - dim G_c`. So the recognition of reduced spaces
  (`TauCeti.SmoothTwoForm.exists_diffeomorph_comp_eq_and_mpullback_eq`) descends the map to a
  diffeomorphism `μ⁻¹(c) / G_c ≅ σ^* T*(Q ⧸ G)`
  (`TauCeti.CotangentBundle.fibrationReducedSpaceDiffeomorph`) carrying the reduced symplectic form
  to the Sternberg form
  (`TauCeti.CotangentBundle.mpullback_fibrationReducedSpaceDiffeomorph_prod_symplecticForm`).

For a coadjoint-fixed `c`, such as `0`, the stabilizer `G_c` is all of `G`; that case is stated
directly on `T*(Q ⧸ G)` by magnetic reduction.

As for magnetic reduction, the statements take as arguments the data `h`, `hreg`, `n` and `d` from
which the Marsden–Weinstein–Meyer theorem builds the atlas of the reduced space; `h` and `hreg` hold
by `TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap` and
`TauCeti.CotangentBundle.differential_momentMap_surjective`.

## Main definitions

* `TauCeti.CotangentBundle.pullbackFibrationReductionMap`: the fibration reduction map into the
  pullback `σ^* T*B` of a cotangent bundle.
* `TauCeti.CotangentBundle.fibrationReducedSpaceDiffeomorph`: the diffeomorphism
  `μ⁻¹(c) / G_c ≅ σ^* T*(Q ⧸ G)`.

## Main results

* `TauCeti.CotangentBundle.fibrationReducedSpaceDiffeomorph_mk`: the diffeomorphism sends the
  orbit of a covector in `μ⁻¹(c)` to its image under the fibration reduction map.
* `TauCeti.CotangentBundle.mpullback_prod_symplecticForm_eq_of_comp_eq`:
  a smooth map out of a quotient of the level that lifts the fibration reduction map pulls the
  Sternberg form back to the descended canonical form.
* `TauCeti.CotangentBundle.mpullback_fibrationReducedSpaceDiffeomorph_prod_symplecticForm`:
  **cotangent bundle reduction at an arbitrary value**, the diffeomorphism pulls the Sternberg
  form back to the reduced symplectic form.

## References

* Jerrold E. Marsden and Matthew Perlmutter, *The orbit bundle picture of cotangent bundle
  reduction*, C. R. Math. Acad. Sci. Soc. R. Can. 22 (2000), 33–54.
* Jerrold E. Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor S. Ratiu,
  *Hamiltonian Reduction by Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, §2.3
  (cotangent bundle reduction, bundle version, and the Sternberg form).
* Juan-Pablo Ortega and Tudor S. Ratiu, *Cotangent bundle reduction*, in *Encyclopedia of
  Mathematical Physics*, Elsevier, 2006 (the fibration version of cotangent reduction).
* Shlomo Sternberg, *Minimal coupling and the symplectic mechanics of a classical particle in the
  presence of a Yang–Mills field*, Proc. Nat. Acad. Sci. U.S.A. 74 (1977), 5253–5254.
-/

public section

noncomputable section

open Bundle Function Manifold Module Set
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

section PullbackBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold I 1 Q]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {Bc : Type*} {ρ : Q → B} {ρc : Q → Bc} {K : Type*} [FunLike K Bc B] {σ : K}
  {α : SmoothForm I Q ℝ 1}

/-! ### The fibration reduction map into the pullback bundle -/

section Map

variable (I IB ρ ρc σ) in
/-- The fibration reduction map read in the pullback `σ^* T*B` of the cotangent bundle of `B`
along `σ : B_c → B`: a covector `p` at `q` goes to the magnetic reduced covector
`TauCeti.CotangentBundle.magneticReductionMap`, viewed in the fibre of `σ^* T*B` over `ρ_c q`.
When `σ ∘ ρ_c = ρ`, composing it with `w ↦ (Bundle.Pullback.lift σ w, π w)`, which identifies
`σ^* T*B` with the fibre product `T*B ×_B B_c`, gives the fibration reduction map
`TauCeti.CotangentBundle.fibrationReductionMap`
(`TauCeti.CotangentBundle.lift_pullbackFibrationReductionMap`). -/
def pullbackFibrationReductionMap (α : SmoothForm I Q ℝ 1) (z : CotangentBundle I Q) :
    TotalSpace (EB →L[ℝ] ℝ) ((σ : Bc → B) *ᵖ fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ) :=
  ⟨ρc z.proj, (magneticReductionMap I IB ρ α z).snd⟩

/-- The fibration reduction map into `σ^* T*B` lies over `ρ_c`. -/
@[simp]
theorem proj_pullbackFibrationReductionMap (z : CotangentBundle I Q) :
    (pullbackFibrationReductionMap I IB ρ ρc σ α z).proj = ρc z.proj :=
  (rfl)

/-- If `σ ∘ ρ_c = ρ`, the canonical map `σ^* T*B → T*B` sends the fibration reduction map into
`σ^* T*B` to the magnetic reduction map. -/
theorem lift_pullbackFibrationReductionMap (hσ : ∀ q, σ (ρc q) = ρ q) (z : CotangentBundle I Q) :
    Pullback.lift σ (pullbackFibrationReductionMap I IB ρ ρc σ α z) =
      magneticReductionMap I IB ρ α z :=
  CotangentBundle.ext (by simp [pullbackFibrationReductionMap, hσ]) fun _ ↦ rfl

/-- If `σ ∘ ρ_c = ρ`, two covectors have the same image under the fibration reduction map into
`σ^* T*B` exactly when they have the same image under the fibration reduction map into the
product `T*B × B_c`. -/
theorem pullbackFibrationReductionMap_eq_pullbackFibrationReductionMap_iff
    (hσ : ∀ q, σ (ρc q) = ρ q)
    {z z' : CotangentBundle I Q} :
    pullbackFibrationReductionMap I IB ρ ρc σ α z = pullbackFibrationReductionMap I IB ρ ρc σ α z' ↔
      fibrationReductionMap I IB ρ ρc α z = fibrationReductionMap I IB ρ ρc α z' := by
  rw [Prod.ext_iff, fst_fibrationReductionMap, fst_fibrationReductionMap,
    snd_fibrationReductionMap, snd_fibrationReductionMap, ← lift_pullbackFibrationReductionMap hσ,
    ← lift_pullbackFibrationReductionMap hσ]
  exact ⟨fun h ↦ ⟨congrArg _ h, congrArg TotalSpace.proj h⟩,
    fun h ↦ Pullback.totalSpace_ext h.2 h.1⟩

end Map

/-! ### Smoothness and the forms -/

section Smooth

variable {EBc HBc : Type*} [NormedAddCommGroup EBc] [NormedSpace ℝ EBc] [TopologicalSpace HBc]
  {IBc : ModelWithCorners ℝ EBc HBc} [TopologicalSpace Bc] [ChartedSpace HBc Bc]
  [ContinuousMapClass K Bc B] [IsManifold I ∞ Q] [IsManifold IB ∞ B] [I.Boundaryless]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {m : WithTop ℕ∞}

/-- **The fibration reduction map into `σ^* T*B` is smooth along smooth families.** If `ρ` is a
smooth submersion with boundaryless source, `ρ_c` and `σ` are smooth with `σ ∘ ρ_c = ρ`, and `f` is
a `C^m` family of covectors `p` at `q` such that `p + α_q` vanishes on the vertical tangent vectors
of `ρ`, then the family of images of `f x` in `σ^* T*B` is `C^m`. -/
theorem contMDiff_pullbackFibrationReductionMap_comp (hρ : IsSubmersion I IB ∞ ρ)
    (hρc : ContMDiff I IBc ∞ ρc) (hσ' : ContMDiff IBc IB ∞ σ) (hσ : ∀ q, σ (ρc q) = ρ q)
    {f : X → CotangentBundle I Q} (hf : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) m f)
    (hz : ∀ x v, mfderiv I IB ρ (f x).proj v = 0 → (f x).snd v + α.val (f x).proj ![v] = 0)
    (hm : m ≤ ∞) :
    ContMDiff IX (IBc.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) m
      (pullbackFibrationReductionMap I IB ρ ρc σ α ∘ f) := by
  refine (Bundle.Pullback.contMDiff_iff σ (hσ'.of_le hm)).2
    ⟨(hρc.of_le hm).comp ((contMDiff_proj _).comp hf), ?_⟩
  simp_rw [comp_apply, lift_pullbackFibrationReductionMap hσ]
  exact contMDiff_magneticReductionMap_comp hρ hf hz hm

/-- **The reduced form in the pullback picture.** Let `ρ` be a smooth submersion with boundaryless
source, `ρ_c` and `σ` smooth maps with `σ ∘ ρ_c = ρ`, and `β_c` a two-form on `B_c` with
`ρ_c^* β_c = dα`. On `σ^* T*B`, the fibre product `T*B ×_B B_c`, take the restriction of
`pr₁^* ω_B - pr₂^* β_c`, its pullback along `w ↦ (Bundle.Pullback.lift σ w, π w)`. Along a smooth
family `f` of covectors `p` at `q` such that `p + α_q` vanishes on the vertical tangent vectors of
`ρ`, the fibration reduction map into `σ^* T*B` pulls this form back to the canonical symplectic
form of `T*Q`. -/
theorem mpullback_pullbackFibrationReductionMap_comp_prod_symplecticForm [IsManifold IBc ∞ Bc]
    [IsManifold IX ∞ X]
    [ContMDiffVectorBundle ∞ (EB →L[ℝ] ℝ) ((σ : Bc → B) *ᵖ fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ)
      IBc]
    (hρ : IsSubmersion I IB ∞ ρ) (hρc : ContMDiff I IBc ∞ ρc) (hσ' : ContMDiff IBc IB ∞ σ)
    (hσ : ∀ q, σ (ρc q) = ρ q) {βc : SmoothTwoForm IBc Bc}
    (hβc : SmoothForm.mpullback ρc hρc βc = mextDerivₗ I 1 α)
    {f : X → CotangentBundle I Q} (hf : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ f)
    (hz : ∀ x v, mfderiv I IB ρ (f x).proj v = 0 → (f x).snd v + α.val (f x).proj ![v] = 0) :
    SmoothForm.mpullback (pullbackFibrationReductionMap I IB ρ ρc σ α ∘ f)
        (contMDiff_pullbackFibrationReductionMap_comp hρ hρc hσ' hσ hf hz le_rfl)
        (SmoothForm.mpullback (fun w ↦ (Pullback.lift σ w, w.proj))
          ((Bundle.Pullback.contMDiff_lift σ hσ').prodMk (contMDiff_proj _))
          (SmoothTwoForm.prod (symplecticForm IB B) (-βc))) =
      SmoothForm.mpullback f hf (symplecticForm I Q) := by
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _
    (contMDiff_fibrationReductionMap_comp hρ hρc hf hz le_rfl) (funext fun x ↦ ?_)]
  · exact mpullback_fibrationReductionMap_comp_prod_symplecticForm hρ hρc hβc hf hz
  · exact Prod.ext ((lift_pullbackFibrationReductionMap hσ _).trans
      (fst_fibrationReductionMap _).symm) (snd_fibrationReductionMap (ρ := ρ) _).symm

/-- **Recognizing the reduced form in the pullback picture.** Let `ρ`, `ρ_c`, `σ` and `β_c` be as in
`TauCeti.CotangentBundle.mpullback_pullbackFibrationReductionMap_comp_prod_symplecticForm`, and `f`
a smooth family of covectors `p` at `q` such that `p + α_q` vanishes on the vertical tangent
vectors of `ρ`. Let `κ : X → R` be a surjective smooth submersion and `η` a two-form on `R` with
`κ^* η = f^* ω`. Then a smooth map `Φ : R → σ^* T*B` with `Φ ∘ κ` equal to the fibration reduction
map along `f` pulls the restriction of `pr₁^* ω_B - pr₂^* β_c` back to `η`. -/
theorem mpullback_prod_symplecticForm_eq_of_comp_eq
    [IsManifold IBc ∞ Bc] [IsManifold IX ∞ X]
    [ContMDiffVectorBundle ∞ (EB →L[ℝ] ℝ) ((σ : Bc → B) *ᵖ fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ)
      IBc]
    {ER HR : Type*} [NormedAddCommGroup ER] [NormedSpace ℝ ER] [TopologicalSpace HR]
    {IR : ModelWithCorners ℝ ER HR} {R : Type*} [TopologicalSpace R] [ChartedSpace HR R]
    [IsManifold IR ∞ R]
    (hρ : IsSubmersion I IB ∞ ρ) (hρc : ContMDiff I IBc ∞ ρc) (hσ' : ContMDiff IBc IB ∞ σ)
    (hσ : ∀ q, σ (ρc q) = ρ q) {βc : SmoothTwoForm IBc Bc}
    (hβc : SmoothForm.mpullback ρc hρc βc = mextDerivₗ I 1 α)
    {f : X → CotangentBundle I Q} (hf : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ f)
    (hz : ∀ x v, mfderiv I IB ρ (f x).proj v = 0 → (f x).snd v + α.val (f x).proj ![v] = 0)
    {κ : X → R} (hκ : IsSubmersion IX IR ∞ κ) (hκs : Surjective κ) {η : SmoothTwoForm IR R}
    (hη : SmoothForm.mpullback κ hκ.contMDiff η = SmoothForm.mpullback f hf (symplecticForm I Q))
    {Φ : R → TotalSpace (EB →L[ℝ] ℝ) ((σ : Bc → B) *ᵖ fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ)}
    (hΦ : ContMDiff IR (IBc.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) ∞ Φ)
    (hΦκ : ∀ x, Φ (κ x) = pullbackFibrationReductionMap I IB ρ ρc σ α (f x)) :
    SmoothForm.mpullback Φ hΦ
        (SmoothForm.mpullback (fun w ↦ (Pullback.lift σ w, w.proj))
          ((Bundle.Pullback.contMDiff_lift σ hσ').prodMk (contMDiff_proj _))
          (SmoothTwoForm.prod (symplecticForm IB B) (-βc))) = η := by
  -- Pulling back along `κ` is injective, and `Φ ∘ κ` is the fibration reduction map along `f`.
  refine SmoothForm.mpullback_injective_of_surjective hκ.contMDiff hκs
    (hκ.surjective_mfderiv (by simp)) ?_
  rw [SmoothForm.mpullback_mpullback, hη, SmoothForm.mpullback_congr (f := Φ ∘ κ) _
    (contMDiff_pullbackFibrationReductionMap_comp hρ hρc hσ' hσ hf hz le_rfl) (funext hΦκ)]
  exact mpullback_pullbackFibrationReductionMap_comp_prod_symplecticForm hρ hρc hσ' hσ hβc hf hz

end Smooth


/-! ### Levels of the cotangent moment map -/

section MomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] [CompleteSpace E] [IsManifold I ∞ Q]
  [MulAction G Q] [ContMDiffSMul IG I ∞ G Q] {c : Module.Dual ℝ (GroupLieAlgebra IG G)}

/-- **The level maps onto the pullback bundle.** Let the vertical tangent vectors of `ρ` be the
orbit directions, its differentials have continuous right inverses, `α` pair every fundamental
vector field with `-c`, `ρ_c` be surjective and `σ ∘ ρ_c = ρ`. The fibration reduction map into
`σ^* T*B` carries the level `μ⁻¹(c)` onto `σ^* T*B`. -/
theorem image_pullbackFibrationReductionMap_preimage_momentMap
    (hker : ∀ q, (mfderiv I IB ρ q).ker = (InfinitesimalAction.fundamental IG G I Q).orbitTangent q)
    (hρ : ∀ q, (mfderiv I IB ρ q).HasRightInverse)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -c ξ) (hρc : Surjective ρc)
    (hσ : ∀ q, σ (ρc q) = ρ q) :
    pullbackFibrationReductionMap I IB ρ ρc σ α '' (momentMap IG G ⁻¹' {c}) = univ := by
  refine eq_univ_of_forall fun w ↦ ?_
  have hw : (Pullback.lift σ w, w.proj) ∈
      fibrationReductionMap I IB ρ ρc α '' (momentMap IG G ⁻¹' {c}) := by
    rw [image_fibrationReductionMap_preimage_momentMap hker hρ hα hρc hσ]
    exact Pullback.lift_proj σ w
  obtain ⟨z, hz, hzw⟩ := hw
  refine ⟨z, hz, Pullback.totalSpace_ext ?_ ?_⟩
  · rw [proj_pullbackFibrationReductionMap]
    exact (snd_fibrationReductionMap (IB := IB) (ρ := ρ) (α := α) z).symm.trans
      (congrArg Prod.snd hzw)
  · rw [lift_pullbackFibrationReductionMap hσ, ← fst_fibrationReductionMap (ρc := ρc), hzw]

end MomentMap

end PullbackBundle

/-! ### The reduced space at an arbitrary value -/

section ReducedSpace

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless] {G : Type*}
  [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Q : Type*}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [MulAction G Q]
  [ContMDiffSMul IG I ∞ G Q] [ContMDiffConstSMul I ∞ G Q] [ProperSMul G Q] [IsCancelSMul G Q]
  {h : (symplecticForm I Q).IsEquivariantMomentMap (momentMap IG G)}
  {α : SmoothForm I Q ℝ 1} {c : Module.Dual ℝ (GroupLieAlgebra IG G)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
  {hαinv : ∀ g ∈ (Lie.coadjointRepresentation ℝ IG G).stabilizer c,
    SmoothForm.mpullback (fun x : Q ↦ g • x) (contMDiff_const_smul g) α = α}
  {hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -c ξ}

variable (hreg : ∀ z, momentMap IG G z = c → Surjective (h.differential z))
  (hn : finrank ℝ (E × (E →L[ℝ] ℝ)) - finrank ℝ (GroupLieAlgebra IG G) = n)
  (d : Lie.EmbeddedLieSubgroupData IG ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) F)

omit [IG.Boundaryless] in
include hn d in
/-- If `dim G ≤ dim Q`, as on a nonempty `Q`, the reduced space `μ⁻¹(c) / G_c` and the pullback
`σ^* T*(Q ⧸ G)` over the orbit bundle `Q ⧸ G_c` have the same dimension
`2 dim Q - dim G - dim G_c`. -/
private theorem finrank_quotientModelSpace_level_eq (hle : finrank ℝ EG ≤ finrank ℝ E) :
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    finrank ℝ (ProperSMul.QuotientModelSpace F (Fin n → ℝ)) =
      finrank ℝ (ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E ×
        (ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)) := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation IG G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hcle := Submodule.finrank_le (Lie.lieSubalgebraOfSubgroup (I := IG)
    ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule
  have hG := finrank_leftInvariantDerivation_eq_modelVectorSpace (I := IG) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hF : finrank ℝ F = finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := IG)
      ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule :=
    d.finrank_eq_finrank_lieSubalgebraOfSubgroup
  -- The Lie algebra `GroupLieAlgebra IG G` is by definition the tangent space `EG` at `1`.
  have hG0 : finrank ℝ (GroupLieAlgebra IG G) = finrank ℝ EG := rfl
  have hEdual : finrank ℝ (E × (E →L[ℝ] ℝ)) = finrank ℝ E + finrank ℝ E := by
    rw [finrank_prod, ContinuousLinearMap.dual_finrank_eq]
  have hlev : finrank ℝ (ProperSMul.QuotientModelSpace F (Fin n → ℝ)) = n - finrank ℝ F := by
    rw [ProperSMul.finrank_quotientModelSpace, Module.finrank_fin_fun]
  have hN : finrank ℝ (ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
        ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E ×
        (ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)) =
      (finrank ℝ E - finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := IG)
        ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule) +
        (finrank ℝ E - finrank ℝ EG) := by
    rw [finrank_prod, ContinuousLinearMap.dual_finrank_eq, ProperSMul.finrank_quotientModelSpace,
      ProperSMul.finrank_quotientModelSpace]
  rw [hlev, hN]
  omega

omit [IG.Boundaryless] in
include hα in
/-- The fibration reduction map into `σ^* T*(Q ⧸ G)`, for the projection `σ` of the orbit bundle,
carries the level `μ⁻¹(c)` onto `σ^* T*(Q ⧸ G)`. -/
private theorem surjective_pullbackFibrationReductionMap_level :
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    Surjective fun z : h.levelSubMulAction c ↦
      pullbackFibrationReductionMap I 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
        (Quotient.mk (MulAction.orbitRel G Q))
        (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q))
        (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q) α
        (z : CotangentBundle I Q) := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  intro w
  obtain ⟨z, hz, rfl⟩ : w ∈ pullbackFibrationReductionMap I 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
      (Quotient.mk (MulAction.orbitRel G Q))
      (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q))
      (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q) α ''
        (momentMap IG G ⁻¹' {c}) := by
    rw [image_pullbackFibrationReductionMap_preimage_momentMap ProperSMul.ker_mfderiv_quotientMk
      (ProperSMul.isSubmersion_quotientMk.hasRightInverse_mfderiv (by simp)) hα
      Quotient.mk_surjective (Subgroup.orbitRelQuotientContinuousMap_mk _)]
    exact mem_univ w
  exact ⟨⟨z, h.mem_levelSubMulAction.2 hz⟩, rfl⟩

omit [IG.Boundaryless] in
include hαinv hα in
/-- On the level `μ⁻¹(c)`, the fibres of the fibration reduction map into `σ^* T*(Q ⧸ G)`, for the
projection `σ` of the orbit bundle, are the orbits of the coadjoint stabilizer `G_c`. -/
private theorem pullbackFibrationReductionMap_eq_pullbackFibrationReductionMap_iff_level
    {z z' : h.levelSubMulAction c} :
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    pullbackFibrationReductionMap I 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
        (Quotient.mk (MulAction.orbitRel G Q))
        (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q))
        (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q) α
        (z : CotangentBundle I Q) =
      pullbackFibrationReductionMap I 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
        (Quotient.mk (MulAction.orbitRel G Q))
        (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q))
        (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q) α
        (z' : CotangentBundle I Q) ↔
      (Quotient.mk _ z : MulAction.orbitRel.Quotient
        ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) (h.levelSubMulAction c)) =
        Quotient.mk _ z' := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  rw [pullbackFibrationReductionMap_eq_pullbackFibrationReductionMap_iff
      (Subgroup.orbitRelQuotientContinuousMap_mk _),
    ProperSMul.fibrationReductionMap_eq_fibrationReductionMap_iff_quotientMk hαinv hα
      (h.mem_levelSubMulAction.1 z.property) (h.mem_levelSubMulAction.1 z'.property), Quotient.eq,
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  -- Translate between elements of `G_c` acting on `T*Q` and on the level.
  refine ⟨fun ⟨g, hg, hgz⟩ ↦ ⟨⟨g, hg⟩⁻¹, Subtype.ext ?_⟩, fun ⟨k, hk⟩ ↦
    ⟨(k⁻¹ : (Lie.coadjointRepresentation ℝ IG G).stabilizer c), (k⁻¹).property, ?_⟩⟩
  · exact (congrArg (g⁻¹ • ·) hgz.symm).trans (inv_smul_smul g _)
  · exact (congrArg ((k⁻¹ : G) • ·) (congrArg Subtype.val hk).symm).trans
      (inv_smul_smul (k : G) _)

include hαinv hα in
private theorem exists_diffeomorph_quotientMk_eq_pullbackFibrationReductionMap :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    ∃ Φ : MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
          (h.levelSubMulAction c) ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)),
          𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
            ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E).prod
            𝓘(ℝ, ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)⟯
        TotalSpace (ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
          (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q *ᵖ
            fun x : MulAction.orbitRel.Quotient G Q ↦
              TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ),
      ∀ z : h.levelSubMulAction c, Φ (Quotient.mk _ z) =
        pullbackFibrationReductionMap I 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
          (Quotient.mk (MulAction.orbitRel G Q))
          (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q))
          (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q) α
          (z : CotangentBundle I Q) := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have hc := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q hc
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q) hc
  have hσ' : ContMDiff _ _ ∞
      (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q) :=
    (Subgroup.isSubmersion_orbitRelQuotientContinuousMap (I := IG) (I' := I) (M := Q)
      (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)).contMDiff
  have hρc := (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := IG) (I' := I) (M := Q)
    hc).contMDiff
  have hi := (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff
  have hz (z : h.levelSubMulAction c) :=
    (momentMap_eq_iff_of_ker_eq (ProperSMul.ker_mfderiv_quotientMk _) hα).1
      (h.mem_levelSubMulAction.1 z.property)
  have hΨ := contMDiff_pullbackFibrationReductionMap_comp ProperSMul.isSubmersion_quotientMk hρc
    hσ' (Subgroup.orbitRelQuotientContinuousMap_mk _) hi hz le_rfl
  have := Bundle.Pullback.contMDiffVectorBundle
    (F := ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
    (E := fun x : MulAction.orbitRel.Quotient G Q ↦
      TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ) (n := ∞) hσ'
  -- On an empty `Q` both sides are empty; otherwise recognize the reduced space.
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · have : IsEmpty (CotangentBundle I Q) := ⟨fun z ↦ isEmptyElim z.proj⟩
    exact ⟨⟨@Equiv.equivOfIsEmpty _ _ inferInstance ⟨fun w ↦ isEmptyElim w.proj⟩, isEmptyElim,
      fun w ↦ isEmptyElim w.proj⟩, isEmptyElim⟩
  -- The form `β_c` with `ρ_c^* β_c = dα`, and the reduced symplectic form `η`.
  obtain ⟨β, hβ, -⟩ :=
    Subgroup.existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ (a := -c) hαinv hα
  obtain ⟨η, ⟨hηs, hη⟩, -⟩ := h.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback hreg
    hn d isSymplectic_symplecticForm mpullback_smul_symplecticForm
  refine (SmoothTwoForm.exists_diffeomorph_comp_eq_and_mpullback_eq
    (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d) Quotient.mk_surjective
    hηs.isNondegenerate hΨ (surjective_pullbackFibrationReductionMap_level (hα := hα))
    (fun _ _ ↦ pullbackFibrationReductionMap_eq_pullbackFibrationReductionMap_iff_level
      (hαinv := hαinv) (hα := hα))
    (finrank_quotientModelSpace_level_eq hn d (finrank_le_of_properSMul_of_isCancelSMul IG G I Q))
    ((mpullback_pullbackFibrationReductionMap_comp_prod_symplecticForm
      ProperSMul.isSubmersion_quotientMk hρc hσ' (Subgroup.orbitRelQuotientContinuousMap_mk _) hβ hi
      hz).trans hη.symm)).imp
    fun Φ hΦ z ↦ congrFun hΦ.1 z

variable (h hαinv hα) in
/-- **Cotangent bundle reduction at an arbitrary value: the orbit bundle picture.** For a free and
proper smooth action of a Lie group `G` on `Q`, a value `c ∈ 𝔤*` with coadjoint stabilizer `G_c`,
and a `G_c`-invariant one-form `α` on `Q` pairing every fundamental vector field with `-c`, the
reduced space `T*Q //_c G = μ⁻¹(c) / G_c` of the cotangent bundle, with the atlas of the
Marsden–Weinstein–Meyer theorem, is diffeomorphic to the pullback `σ^* T*(Q ⧸ G)` of the cotangent
bundle of `Q ⧸ G` along the projection `σ : Q ⧸ G_c → Q ⧸ G` of the orbit bundle, that is to the
fibre product `T*(Q ⧸ G) ×_{Q ⧸ G} Q ⧸ G_c`. The diffeomorphism sends the orbit of a covector `p`
at `q` in `μ⁻¹(c)` to the point over `[q] ∈ Q ⧸ G_c` given by the unique covector `p'` at
`[q] ∈ Q ⧸ G` with `p + α_q = p' ∘ dρ_q`
(`TauCeti.CotangentBundle.fibrationReducedSpaceDiffeomorph_mk`). It carries the reduced symplectic
form to the restriction of `pr₁^* ω - pr₂^* β_c`, where `ρ_c^* β_c = dα`
(`TauCeti.CotangentBundle.mpullback_fibrationReducedSpaceDiffeomorph_prod_symplecticForm`).

The hypotheses `h` and `hreg` are those of the atlas: they hold by
`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap` and
`TauCeti.CotangentBundle.differential_momentMap_surjective`. -/
def fibrationReducedSpaceDiffeomorph :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
        (h.levelSubMulAction c) ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)),
        𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E).prod
          𝓘(ℝ, ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)⟯
      TotalSpace (ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
        (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q *ᵖ
          fun x : MulAction.orbitRel.Quotient G Q ↦
            TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ) :=
  (exists_diffeomorph_quotientMk_eq_pullbackFibrationReductionMap (hαinv := hαinv) (hα := hα) hreg
    hn d).choose

/-- **The orbit-bundle diffeomorphism of cotangent reduction sends the orbit of a covector in
`μ⁻¹(c)` to its image under the fibration reduction map**: the point of `σ^* T*(Q ⧸ G)` over
`[q] ∈ Q ⧸ G_c` given by the unique covector `p'` at `[q] ∈ Q ⧸ G` with `p + α_q = p' ∘ dρ_q`. -/
@[simp]
theorem fibrationReducedSpaceDiffeomorph_mk (z : h.levelSubMulAction c) :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    fibrationReducedSpaceDiffeomorph h hαinv hα hreg hn d (Quotient.mk _ z) =
      pullbackFibrationReductionMap I 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
        (Quotient.mk (MulAction.orbitRel G Q))
        (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q))
        (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q) α
        (z : CotangentBundle I Q) :=
  (exists_diffeomorph_quotientMk_eq_pullbackFibrationReductionMap (hαinv := hαinv) (hα := hα) hreg
    hn d).choose_spec z

/-- **Cotangent bundle reduction at an arbitrary value: the symplectic forms.** Let `β_c` be a
two-form on the orbit bundle `Q ⧸ G_c` with `ρ_c^* β_c = dα`, which exists
(`Subgroup.existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ`) and is closed, since its
pullback `dα` along the surjective submersion `ρ_c` is
(`Manifold.IsSubmersion.isClosed_mpullback_iff`, as in
`ProperSMul.exists_isClosed_and_mpullback_fibrationReductionMap_comp_prod_symplecticForm`); along
the fibres of `Q ⧸ G_c → Q ⧸ G` it is minus the Kirillov–Kostant–Souriau form
(`Subgroup.eval₂_mfderiv_orbitRelQuotientMk_fundamentalVectorField`). The orbit-bundle
diffeomorphism `μ⁻¹(c) / G_c ≅ σ^* T*(Q ⧸ G)` pulls the Sternberg form, the restriction of
`pr₁^* ω - pr₂^* β_c` along `w ↦ (Bundle.Pullback.lift σ w, π w)` from `T*(Q ⧸ G) × Q ⧸ G_c`, back
to the reduced symplectic form `η` of the Marsden–Weinstein–Meyer theorem, the form on the reduced
space with `π^* η = i^* ω` for the orbit projection `π` and the inclusion `i` of the level into
`T*Q`. -/
theorem mpullback_fibrationReducedSpaceDiffeomorph_prod_symplecticForm :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q)
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    haveI := Bundle.Pullback.contMDiffVectorBundle
      (F := ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
      (E := fun x : MulAction.orbitRel.Quotient G Q ↦
        TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ) (n := ∞)
      (f := ((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q)
      (Subgroup.isSubmersion_orbitRelQuotientContinuousMap (I := IG) (I' := I) (M := Q)
        (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)).contMDiff
    ∀ {β : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E)
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q)},
      SmoothForm.mpullback
          (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q))
          (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := IG) (I' := I) (M := Q)
            (Lie.isClosed_stabilizer_coadjointRepresentation IG c)).contMDiff β =
        mextDerivₗ I 1 α →
      ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
          (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
            (h.levelSubMulAction c)),
        SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
            SmoothForm.mpullback Subtype.val
              (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff (symplecticForm I Q) →
          SmoothForm.mpullback (fibrationReducedSpaceDiffeomorph h hαinv hα hreg hn d)
              (fibrationReducedSpaceDiffeomorph h hαinv hα hreg hn d).contMDiff
              (SmoothForm.mpullback (fun w ↦
                (Pullback.lift (((Lie.coadjointRepresentation ℝ IG G).stabilizer
                  c).orbitRelQuotientContinuousMap Q) w, w.proj))
                ((Bundle.Pullback.contMDiff_lift
                  (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap
                    Q)
                  (Subgroup.isSubmersion_orbitRelQuotientContinuousMap (I := IG) (I' := I)
                    (M := Q)
                    (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)).contMDiff).prodMk
                  (contMDiff_proj _))
                (SmoothTwoForm.prod (symplecticForm 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
                  (MulAction.orbitRel.Quotient G Q)) (-β))) = η := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have hc := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q hc
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q) hc
  have hσ' : ContMDiff _ _ ∞
      (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q) :=
    (Subgroup.isSubmersion_orbitRelQuotientContinuousMap (I := IG) (I' := I) (M := Q)
      (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)).contMDiff
  have := Bundle.Pullback.contMDiffVectorBundle
    (F := ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
    (E := fun x : MulAction.orbitRel.Quotient G Q ↦
      TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ) (n := ∞) hσ'
  have hρc := (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := IG) (I' := I) (M := Q)
    hc).contMDiff
  have hi := (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff
  have hz (z : h.levelSubMulAction c) :=
    (momentMap_eq_iff_of_ker_eq (ProperSMul.ker_mfderiv_quotientMk _) hα).1
      (h.mem_levelSubMulAction.1 z.property)
  have hp := h.isSubmersion_quotientMk_levelSubMulAction hreg hn d
  intro β hβ η hη
  -- The diffeomorphism composed with the orbit projection is the fibration reduction map into
  -- `σ^* T*(Q ⧸ G)` on the level.
  exact mpullback_prod_symplecticForm_eq_of_comp_eq
    ProperSMul.isSubmersion_quotientMk hρc hσ' (Subgroup.orbitRelQuotientContinuousMap_mk _) hβ hi
    hz hp Quotient.mk_surjective hη _ (fibrationReducedSpaceDiffeomorph_mk hreg hn d)

end ReducedSpace

end TauCeti.CotangentBundle
