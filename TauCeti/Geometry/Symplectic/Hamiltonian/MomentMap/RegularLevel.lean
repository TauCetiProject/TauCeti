/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Involutive
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Basis

/-!
# Regular levels of moment maps

Let `μ : M → 𝔤*` be a moment map of an infinitesimal action `Z ↦ Z_M` of a real Lie algebra `𝔤` on
a manifold with a two-form `σ`, so that `⟨dμ_x(v), Z⟩ = σ(Z_M x, v)`. Read in a basis `b` of `𝔤`,
the components `μ_{b_i}` of `μ` form a family of functions. At points where the form is
nondegenerate, the regular points of this family are exactly the points where the action is locally
free (`TauCeti.SmoothTwoForm.IsMomentMap.isRegularPoint_iff_isotropy_eq_bot`). The components
pairwise Poisson-commute wherever the cocycle of `μ` vanishes and `μ(x)` is coadjoint-fixed
(`TauCeti.SmoothTwoForm.IsMomentMap.poissonBracket_eq_zero`, in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap`).

So the results on common levels of Poisson-commuting functions apply: for a nondegenerate form, a
parametrization of a level `μ = c` of the dimension `dim M - dim 𝔤`, at whose points the action is
locally free and the cocycle of `μ` vanishes, is a coisotropic map when `c` is coadjoint-fixed
(`TauCeti.SmoothTwoForm.IsMomentMap.isCoisotropicMap_of_forall_eq`), and a Lagrangian map when
moreover `2 dim 𝔤 = dim M`
(`TauCeti.SmoothTwoForm.IsMomentMap.isLagrangianMap_of_forall_eq`).

## References

* M. F. Atiyah, *Convexity and commuting Hamiltonians*, Bull. London Math. Soc. 14 (1982), 1–15.
* V. Guillemin, S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513.
-/

public section

open Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤}

variable {ι : Type*} [Fintype ι]

/-- The components `x ↦ (μ x (b i))ᵢ` of a moment map along a finite family `b` of elements of
`𝔤`, such as a basis, form a differentiable map to `ι → ℝ`. -/
theorem mdifferentiableAt_components (h : σ.IsMomentMap a μ) (b : ι → 𝔤) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, ι → ℝ) (fun y i ↦ μ y (b i)) x :=
  mdifferentiableAt_pi_space.2 fun i ↦ h.mdifferentiableAt (b i) x

/-- The components `x ↦ (μ x (b i))ᵢ` of a moment map along a finite family `b` of elements of
`𝔤`, such as a basis, form a smooth map to `ι → ℝ`. -/
theorem contMDiff_components (h : σ.IsMomentMap a μ) (b : ι → 𝔤) :
    ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ fun y i ↦ μ y (b i) :=
  contMDiff_pi_module_iff.2 fun i ↦ h.contMDiff (b i)

/-- The derivative of the components of a moment map along a finite family `b` of elements of
`𝔤` is the differential `dμ_x` evaluated on that family. -/
theorem mfderiv_components_apply (h : σ.IsMomentMap a μ) (b : ι → 𝔤) (x : M)
    (v : TangentSpace I x) (i : ι) :
    mfderiv I 𝓘(ℝ, ι → ℝ) (fun y i ↦ μ y (b i)) x v i = h.differential x v (b i) := by
  have := congrArg (fun L ↦ L v) (mvfderiv_apply (h.mdifferentiableAt_components b x) i)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at this
  rw [h.differential_apply, this, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply]

/-- The tuple `b.momentumMap μ` of components of a momentum map `μ : M → 𝔤*` in a finite basis `b`
of `𝔤` is differentiable. -/
theorem mdifferentiableAt_momentumMap (h : σ.IsMomentMap a μ) (b : Basis ι ℝ 𝔤) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, ι → ℝ) (b.momentumMap μ) x := by
  rw [Basis.momentumMap_def]
  exact h.mdifferentiableAt_components b x

/-- The tuple `b.momentumMap μ` of components of a momentum map `μ : M → 𝔤*` in a finite basis `b`
of `𝔤` is smooth. -/
theorem contMDiff_momentumMap (h : σ.IsMomentMap a μ) (b : Basis ι ℝ 𝔤) :
    ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (b.momentumMap μ) := by
  rw [Basis.momentumMap_def]
  exact h.contMDiff_components b

/-- The derivative of the tuple `b.momentumMap μ` of components of a momentum map `μ : M → 𝔤*` in a
finite basis `b` of `𝔤` is the differential `dμ_x` evaluated on the basis. -/
theorem mfderiv_momentumMap_apply (h : σ.IsMomentMap a μ) (b : Basis ι ℝ 𝔤) (x : M)
    (v : TangentSpace I x) (i : ι) :
    mfderiv I 𝓘(ℝ, ι → ℝ) (b.momentumMap μ) x v i = h.differential x v (b i) := by
  rw [Basis.momentumMap_def]
  exact h.mfderiv_components_apply b x v i

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Let `b` be a basis of a space `V` and `f : V → 𝔤` a linear map, such as the inclusion of a
subspace of `𝔤`. The derivative of the components `x ↦ (μ x (f (b i)))ᵢ` of a moment map is
`v ↦ dμ_x(v) ∘ f` read in the dual basis of `b`. -/
theorem mfderiv_components_eq_dualBasis_equivFun_comp [DecidableEq ι] (h : σ.IsMomentMap a μ)
    (f : V →ₗ[ℝ] 𝔤) (b : Basis ι ℝ V) (x : M) :
    ⇑(mfderiv I 𝓘(ℝ, ι → ℝ) (fun y i ↦ μ y (f (b i))) x) =
      ⇑b.dualBasis.equivFun ∘ ⇑(f.dualMap ∘ₗ h.differential x) := by
  funext v i
  rw [Function.comp_apply, Basis.dualBasis_equivFun, LinearMap.comp_apply,
    LinearMap.dualMap_apply, h.mfderiv_components_apply]

/-- Let `b` be a basis of a space `V` and `f : V → 𝔤` a linear map. The components
`x ↦ (μ x (f (b i)))ᵢ` of a moment map have a regular point at `x` exactly when
`v ↦ dμ_x(v) ∘ f` is surjective. -/
theorem isRegularPoint_components_iff_surjective_dualMap_comp (h : σ.IsMomentMap a μ)
    (f : V →ₗ[ℝ] 𝔤) (b : Basis ι ℝ V) {x : M} :
    IsRegularPoint I 𝓘(ℝ, ι → ℝ) (fun y i ↦ μ y (f (b i))) x ↔
      Function.Surjective (f.dualMap ∘ₗ h.differential x) := by
  classical
  rw [isRegularPoint_iff, h.mfderiv_components_eq_dualBasis_equivFun_comp f b]
  exact EquivLike.comp_surjective _ b.dualBasis.equivFun

/-- Let `b` be a basis of a space `V` and `f : V → 𝔤` a linear map. The derivative of the
components `x ↦ (μ x (f (b i)))ᵢ` of a moment map has the kernel of `v ↦ dμ_x(v) ∘ f`. -/
theorem ker_mfderiv_components_eq_ker_dualMap_comp (h : σ.IsMomentMap a μ) (f : V →ₗ[ℝ] 𝔤)
    (b : Basis ι ℝ V) (x : M) :
    LinearMap.ker (mfderiv I 𝓘(ℝ, ι → ℝ) (fun y i ↦ μ y (f (b i))) x).toLinearMap =
      LinearMap.ker (f.dualMap ∘ₗ h.differential x) := by
  classical
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    h.mfderiv_components_eq_dualBasis_equivFun_comp f b, Function.comp_apply]
  exact b.dualBasis.equivFun.map_eq_zero_iff

/-- The components of a moment map in a basis `b` of `𝔤` have a regular point at `x` exactly when
the differential `dμ_x` is surjective: their derivative is `dμ_x` read in the dual basis. -/
theorem isRegularPoint_components_iff (h : σ.IsMomentMap a μ) (b : Basis ι ℝ 𝔤) {x : M} :
    IsRegularPoint I 𝓘(ℝ, ι → ℝ) (b.momentumMap μ) x ↔
      Function.Surjective (h.differential x) :=
  (h.isRegularPoint_components_iff_surjective_dualMap_comp LinearMap.id b).trans <| by
    rw [LinearMap.dualMap_id, LinearMap.id_comp]

/-- The derivative of the components of a moment map in a basis `b` of `𝔤` has the kernel of the
differential `dμ_x`. -/
theorem ker_mfderiv_components_eq_ker_differential (h : σ.IsMomentMap a μ) (b : Basis ι ℝ 𝔤)
    (x : M) :
    LinearMap.ker (mfderiv I 𝓘(ℝ, ι → ℝ) (b.momentumMap μ) x).toLinearMap =
      LinearMap.ker (h.differential x) :=
  (h.ker_mfderiv_components_eq_ker_dualMap_comp LinearMap.id b x).trans <| by
    rw [LinearMap.dualMap_id, LinearMap.id_comp]

variable [FiniteDimensional ℝ E]

/-- **Regular points of a moment map.** At a point where the form is nondegenerate, the components
`μ_{b_i}` of a moment map in a basis `b` of `𝔤` have a regular point exactly where the action is
locally free. -/
theorem isRegularPoint_iff_isotropy_eq_bot (h : σ.IsMomentMap a μ) (b : Basis ι ℝ 𝔤) {x : M}
    (hσx : (σ.bilinFormAt x).Nondegenerate) :
    IsRegularPoint I 𝓘(ℝ, ι → ℝ) (b.momentumMap μ) x ↔ a.isotropy x = ⊥ :=
  (h.isRegularPoint_components_iff b).trans (h.differential_surjective_iff hσx)

variable (hσ : σ.IsNondegenerate)
include hσ

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {g : N → M} {c : Module.Dual ℝ 𝔤}

/-- **Regular levels are coisotropic.** Let `g : N → M` map into the level `μ = c` of a moment map,
with injective derivatives, from a manifold of dimension `dim M - dim 𝔤`. If the action is locally
free and the cocycle of `μ` vanishes at every point of the image, and `c` is coadjoint-fixed,
then `g` is a coisotropic map. -/
theorem isCoisotropicMap_of_forall_eq (h : σ.IsMomentMap a μ)
    (hg : ∀ p, μ (g p) = c) (hfree : ∀ p, a.isotropy (g p) = ⊥)
    (hc : ∀ p, σ.momentCocycle a μ (g p) = 0) (hcμ : lieAnnihilator ℝ 𝔤 c = ⊤)
    (hinj : ∀ p, Function.Injective (mfderiv J I g p))
    (hdim : finrank ℝ E' + finrank ℝ 𝔤 = finrank ℝ E) : hσ.IsCoisotropicMap J g := by
  rcases isEmpty_or_nonempty N with _ | ⟨⟨p₀⟩⟩
  · exact hσ.isCoisotropicMap_iff.2 fun p ↦ isEmptyElim p
  have := a.finiteDimensional_of_isotropy_eq_bot _ (hfree p₀)
  let b := Module.finBasis ℝ 𝔤
  refine hσ.isCoisotropicMap_of_forall_eq (F := b.momentumMap μ) (c := fun i ↦ c (b i))
    (fun p ↦ funext fun i ↦ by rw [Basis.momentumMap_apply, hg])
    (fun p ↦ (h.isRegularPoint_iff_isotropy_eq_bot b
      (hσ.nondegenerate_bilinFormAt _)).2 (hfree p))
    (fun p i j ↦ h.poissonBracket_eq_zero (hc p) (by rwa [hg]) (b i) (b j))
    hinj ?_
  rwa [Fintype.card_fin]

/-- **Regular levels of a moment map of half dimension are Lagrangian.** Let `g : N → M` map into
the level `μ = c` of a moment map, with injective derivatives, where `2 dim 𝔤 = dim M` and
`dim N = dim 𝔤`. If the action is locally free and the cocycle of `μ` vanishes at every point of the
image, and `c` is coadjoint-fixed, then `g` is a Lagrangian map. -/
theorem isLagrangianMap_of_forall_eq (h : σ.IsMomentMap a μ)
    (hg : ∀ p, μ (g p) = c) (hfree : ∀ p, a.isotropy (g p) = ⊥)
    (hc : ∀ p, σ.momentCocycle a μ (g p) = 0) (hcμ : lieAnnihilator ℝ 𝔤 c = ⊤)
    (hinj : ∀ p, Function.Injective (mfderiv J I g p)) (hdimN : finrank ℝ E' = finrank ℝ 𝔤)
    (hdim : 2 * finrank ℝ 𝔤 = finrank ℝ E) : hσ.IsLagrangianMap J g := by
  rcases isEmpty_or_nonempty N with _ | ⟨⟨p₀⟩⟩
  · exact hσ.isLagrangianMap_iff_forall.2 fun p ↦ isEmptyElim p
  have := a.finiteDimensional_of_isotropy_eq_bot _ (hfree p₀)
  let b := Module.finBasis ℝ 𝔤
  refine hσ.isLagrangianMap_of_forall_eq (F := b.momentumMap μ) (c := fun i ↦ c (b i))
    (fun p ↦ funext fun i ↦ by rw [Basis.momentumMap_apply, hg])
    (fun p ↦ (h.isRegularPoint_iff_isotropy_eq_bot b
      (hσ.nondegenerate_bilinFormAt _)).2 (hfree p))
    (fun p i j ↦ h.poissonBracket_eq_zero (hc p) (by rwa [hg]) (b i) (b j))
    hinj ?_ ?_
  · rwa [Fintype.card_fin]
  · rwa [Fintype.card_fin]

end IsMomentMap

end SmoothTwoForm

end TauCeti
