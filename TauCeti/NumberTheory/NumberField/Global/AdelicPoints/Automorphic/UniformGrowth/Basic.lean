/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.KFinite
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Functions of uniform moderate growth on the adelic points of a smooth affine group

Let `G = Spec H` be a smooth affine group over a number field `K`, and let `K_∞ = ∏_w K_w` be a
product of maximal compact subgroups of the groups `G(K_w)`, over the infinite places `w`. The space
`𝒯([G])` of functions of *uniform moderate growth* on `[G] = G(K) \ G(𝔸_K)` consists of the smooth
functions of finite level which are right `K_∞`-finite and for which there is one exponent `N` such
that all derivatives `R(u) f`, for `u` in the complex enveloping algebra, are `O(‖g‖ ^ N)`. Without
the condition of `K_∞`-finiteness this is the space of Beuzart-Plessis, Chaudouard and Zydor, which
is `TauCeti.adelicSmoothFunctions.uniformModerateGrowth`. The theory for general groups is that of
`TauCeti.adelicSmoothFunctions.kFiniteUniformModerateGrowth`.

This space is larger than the space of automorphic forms: no finiteness under the centre of the
enveloping algebra is imposed. That finiteness is lost under many operations, for instance under
truncation or multiplication of functions, whereas growth estimates for all derivatives are what the
theory of reduction uses. For a reductive group every automorphic form lies in `𝒯([G])`, since the
growth estimate for a function finite under `K_∞` and the centre holds for all its derivatives. So
the automorphic forms are the functions in `𝒯([G])` which are finite under the centre.

The theorem that automorphic forms have uniform moderate growth assumes a Cartan decomposition of
the real Lie group `∏_w G(K_w)` with maximal compact subgroup `K_∞`, in the form of a
`Lie.ReductiveCartanDatum`. This is where reductivity enters.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.uniformModerateGrowth`: the space `𝒯([G])`.
* `TauCeti.AdelicPoints.AutomorphicData.uniformModerateGrowthSubrepresentation`: the action on it of
  the normalizer of `K_∞` and of `G(𝔸_{K,f})`.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.mem_uniformModerateGrowth_iff_adelicPoints`: the conditions
  read on `G(𝔸_K)`.
* `TauCeti.AdelicPoints.AutomorphicData.representation_mem_uniformModerateGrowth`: stability under
  the enveloping algebra.
* `TauCeti.AdelicPoints.AutomorphicData.map_rightTranslate_uniformModerateGrowth`,
  `TauCeti.AdelicPoints.AutomorphicData.uniformModerateGrowth_eq`: the space depends only on the
  maximal compact subgroups, and conjugating them translates it.
* `TauCeti.AdelicPoints.AutomorphicData.comapSmoothFunctions_mem_uniformModerateGrowth`: pullback
  along a homomorphism `G' → G`, such as the inclusion of a closed subgroup, which maps the maximal
  compact subgroups `K'_w` of `G'` into the subgroups `K_w`.
* `AutomorphicData.automorphicForms_le_uniformModerateGrowth`,
  `AutomorphicData.mem_automorphicForms_iff_mem_uniformModerateGrowth_and_isCenterFinite`:
  automorphic forms are the functions in `𝒯([G])` finite under the centre.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.2–4.3.
* J. Franke, *Harmonic analysis in weighted `L₂`-spaces*, Ann. Sci. École Norm. Sup. (4) 31
  (1998), §2.3, p. 198.
* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField ContDiff Manifold Pointwise TensorProduct
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints.AutomorphicData

open PointTopology TauCeti.UniversalEnvelopingAlgebra

universe u
variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H] (d d' : AutomorphicData K H)

local notation "I" => infinitePointsModel K H
local notation "Γ" => rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H
local notation "R" => adelicSmoothFunctions.rightTranslate (infinitePointsModel K H) _
  (FiniteAdelicPoints (𝓞 K) K H)

/-- **The space `𝒯([G])` of functions of uniform moderate growth** on `G(K) \ G(𝔸_K)`, for the
maximal compact subgroup `K_∞` and the height of the data `d`: the left `G(K)`-invariant smooth
functions of finite level which are right `K_∞`-finite and all of whose derivatives are bounded by
multiples of one power of the height. -/
def uniformModerateGrowth : Submodule ℂ (smoothFunctions K H) :=
  adelicSmoothFunctions.kFiniteUniformModerateGrowth I d.height Γ d.compactSubgroupAtInfinity

theorem uniformModerateGrowth_def :
    d.uniformModerateGrowth = adelicSmoothFunctions.kFiniteUniformModerateGrowth I d.height Γ
      d.compactSubgroupAtInfinity :=
  (rfl)

variable {d d'} {f : smoothFunctions K H}

/-- A function lies in `𝒯([G])` when it is `K_∞`-finite and of uniform moderate growth in the sense
of `TauCeti.adelicSmoothFunctions.uniformModerateGrowth`. -/
theorem mem_uniformModerateGrowth :
    f ∈ d.uniformModerateGrowth ↔
      Representation.IsGFinite
        ((R).comp ((MonoidHom.inl _ _).comp d.compactSubgroupAtInfinity.subtype)) f ∧
      f ∈ adelicSmoothFunctions.uniformModerateGrowth I d.height Γ := by
  rw [uniformModerateGrowth_def, adelicSmoothFunctions.mem_kFiniteUniformModerateGrowth]

/-- **Functions of uniform moderate growth as functions on `G(𝔸_K)`.** A smooth function of finite
level lies in `𝒯([G])` if and only if it is invariant under left translation by the rational points,
finite under `K_∞`, and for some `N` every derivative `R(u) f` is bounded by a multiple of the
`N`-th power of the height of the closed immersion. -/
theorem mem_uniformModerateGrowth_iff_adelicPoints :
    f ∈ d.uniformModerateGrowth ↔
      (∀ (γ : WithConv (H →ₐ[K] K)) (x : AdelicPoints (𝓞 K) K H),
        f.val (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H (diagonal (𝓞 K) K H γ * x)) =
          f.val (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H x)) ∧
      Representation.IsGFinite
        ((R).comp ((MonoidHom.inl _ _).comp d.compactSubgroupAtInfinity.subtype)) f ∧
      ∃ N : ℝ, ∀ u : UniversalEnvelopingAlgebra ℂ
          (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ w, InfiniteLocalPoints K H w)),
        ∃ C : ℝ, ∀ x : AdelicPoints (𝓞 K) K H,
        ‖(representation ℂ _ (smoothFunctions K H) u f).val
          (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H x)‖ ≤
            C * AdelicPoints.height d.embedding.coord x ^ N := by
  rw [mem_uniformModerateGrowth, adelicSmoothFunctions.mem_uniformModerateGrowth d.one_le_height,
    ← forall_mem_rationalSubgroupOfInfinitePlacesFinite_mul_eq_iff,
    ← adelicSmoothFunctions.mem_leftInvariant_iff, and_left_comm]
  simp only [adelicSmoothFunctions.mem_uniformGrowth_iff_exists_norm_le
    fun x ↦ zero_le_one.trans (d.one_le_height x),
    (EquivLike.surjective (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H)).forall,
    height_infinitePlacesFiniteContinuousMulEquiv]

theorem mem_leftInvariant_of_mem_uniformModerateGrowth (hf : f ∈ d.uniformModerateGrowth) :
    f ∈ adelicSmoothFunctions.leftInvariant I Γ :=
  adelicSmoothFunctions.uniformModerateGrowth_le_leftInvariant (mem_uniformModerateGrowth.1 hf).2

/-- Every derivative of a function in `𝒯([G])` has moderate growth. -/
theorem hasModerateGrowth_representation_of_mem_uniformModerateGrowth
    (hf : f ∈ d.uniformModerateGrowth)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ w, InfiniteLocalPoints K H w))) :
    HasModerateGrowth d.height (representation ℂ _ (smoothFunctions K H) u f).val :=
  adelicSmoothFunctions.hasModerateGrowth_representation_of_mem_uniformModerateGrowth
    d.one_le_height (mem_uniformModerateGrowth.1 hf).2 u

/-- The space `𝒯([G])` is stable under the enveloping algebra. -/
theorem representation_mem_uniformModerateGrowth (hf : f ∈ d.uniformModerateGrowth)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ w, InfiniteLocalPoints K H w))) :
    representation ℂ _ (smoothFunctions K H) u f ∈ d.uniformModerateGrowth := by
  rw [uniformModerateGrowth_def] at hf ⊢
  exact adelicSmoothFunctions.representation_mem_kFiniteUniformModerateGrowth hf u

/-- The space `𝒯([G])` is stable under right differentiation. -/
theorem lie_mem_uniformModerateGrowth (hf : f ∈ d.uniformModerateGrowth)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I (∀ w, InfiniteLocalPoints K H w)) :
    ⁅X, f⁆ ∈ d.uniformModerateGrowth := by
  simpa only [representation_ι_apply] using
    representation_mem_uniformModerateGrowth hf (UniversalEnvelopingAlgebra.ι ℂ X)

/-- A function in `𝒯([G])` which is finite under the centre of the enveloping algebra is an
automorphic form. -/
theorem mem_automorphicForms_of_mem_uniformModerateGrowth (hf : f ∈ d.uniformModerateGrowth)
    (hZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ w, InfiniteLocalPoints K H w)) f) :
    f ∈ d.automorphicForms :=
  mem_automorphicForms.2 <|
    adelicSmoothFunctions.isAutomorphicForm_of_mem_kFiniteUniformModerateGrowth d.one_le_height
      (d.uniformModerateGrowth_def ▸ hf) hZ

/-- The constant functions have uniform moderate growth. -/
@[simp]
theorem algebraMap_mem_uniformModerateGrowth (c : ℂ) :
    algebraMap ℂ (smoothFunctions K H) c ∈ d.uniformModerateGrowth := by
  rw [uniformModerateGrowth_def]
  exact adelicSmoothFunctions.algebraMap_mem_kFiniteUniformModerateGrowth c

/-- The constant function one has uniform moderate growth. -/
@[simp]
theorem one_mem_uniformModerateGrowth : 1 ∈ d.uniformModerateGrowth := by
  simpa using algebraMap_mem_uniformModerateGrowth (d := d) 1

/-! ### Right translation -/

/-- **Right translation identifies the spaces for conjugate maximal compact subgroups.** If
`K'_w = y_w K_w y_w⁻¹` for every infinite place `w`, then right translation by `y` carries the
functions of uniform moderate growth for `(K_w)` onto those for `(K'_w)`. The finite component of
`y` is arbitrary. -/
theorem map_rightTranslate_uniformModerateGrowth
    (y : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H)
    (h : ∀ w, d'.compactSubgroup w = MulAut.conj (y.1 w) • d.compactSubgroup w) :
    d.uniformModerateGrowth.map (R y) = d'.uniformModerateGrowth := by
  have hK : d'.compactSubgroupAtInfinity = MulAut.conj y.1 • d.compactSubgroupAtInfinity := by
    rw [compactSubgroupAtInfinity_def, compactSubgroupAtInfinity_def, Subgroup.conj_smul_pi,
      funext h]
  have hy (z) : HasModerateGrowth d.height fun x ↦ d.height (x * z) := by
    simpa only [coe_groupHeight] using d.groupHeight.hasModerateGrowth_self_comp_mul_right z
  rw [uniformModerateGrowth_def, uniformModerateGrowth_def, hK,
    adelicSmoothFunctions.map_rightTranslate_kFiniteUniformModerateGrowth d.one_le_height
      (hy y) (hy y⁻¹)]
  exact adelicSmoothFunctions.kFiniteUniformModerateGrowth_congr d.one_le_height d'.one_le_height
    (d'.hasModerateGrowth_height d) (d.hasModerateGrowth_height d')

variable (d d') in
/-- **Independence of the choices.** The space `𝒯([G])` depends only on the maximal compact
subgroups at infinity, not on the closed immersion defining the height or on the integral model. -/
theorem uniformModerateGrowth_eq (h : d.compactSubgroup = d'.compactSubgroup) :
    d.uniformModerateGrowth = d'.uniformModerateGrowth := by
  simpa [Module.End.one_eq_id] using
    map_rightTranslate_uniformModerateGrowth (d := d) (d' := d') 1 fun w ↦ by simp [h]

variable (d) in
/-- **The action on `𝒯([G])` by right translation** of the normalizer of `K_∞`, in particular of
`K_∞`, and of the finite adelic points. -/
def uniformModerateGrowthSubrepresentation :
    Subrepresentation ((R).comp ((Subgroup.normalizer (d.compactSubgroupAtInfinity :
      Set (∀ w, InfiniteLocalPoints K H w))).subtype.prodMap (MonoidHom.id _))) :=
  adelicSmoothFunctions.kFiniteUniformModerateGrowthSubrepresentation I Γ
    d.compactSubgroupAtInfinity d.one_le_height fun _ ↦ by
      simpa only [coe_groupHeight] using d.groupHeight.hasModerateGrowth_self_comp_mul_right _

@[simp]
theorem uniformModerateGrowthSubrepresentation_toSubmodule :
    d.uniformModerateGrowthSubrepresentation.toSubmodule = d.uniformModerateGrowth := by
  rw [uniformModerateGrowth, uniformModerateGrowthSubrepresentation,
    adelicSmoothFunctions.kFiniteUniformModerateGrowthSubrepresentation_toSubmodule]

@[simp]
theorem mem_uniformModerateGrowthSubrepresentation :
    f ∈ d.uniformModerateGrowthSubrepresentation ↔ f ∈ d.uniformModerateGrowth := by
  rw [← Subrepresentation.mem_toSubmodule, uniformModerateGrowthSubrepresentation_toSubmodule]

/-- The action of `G(𝔸_{K,f})` on `𝒯([G])` is smooth: every function is fixed by an open subgroup
of the finite adelic points. -/
instance isSmooth_uniformModerateGrowthSubrepresentation :
    Representation.IsSmooth (d.uniformModerateGrowthSubrepresentation.toRepresentation.comp
      (MonoidHom.inr (Subgroup.normalizer (d.compactSubgroupAtInfinity :
        Set (∀ w, InfiniteLocalPoints K H w))) (FiniteAdelicPoints (𝓞 K) K H))) :=
  adelicSmoothFunctions.isSmooth_toRepresentation_comp_inr _

/-! ### Automorphic forms -/

/-- **Automorphic forms have uniform moderate growth**, if `K_∞` is the maximal compact subgroup of
a Cartan decomposition of the real reductive group `∏_w G(K_w)`. -/
theorem automorphicForms_le_uniformModerateGrowth
    (C : Lie.ReductiveCartanDatum I (∀ w, InfiniteLocalPoints K H w))
    (hC : C.fixedSubgroup = d.compactSubgroupAtInfinity) :
    d.automorphicForms ≤ d.uniformModerateGrowth := fun f hf ↦ by
  rw [uniformModerateGrowth_def, ← hC, ← coe_groupHeight]
  rw [mem_automorphicForms, ← hC, ← coe_groupHeight] at hf
  exact adelicSmoothFunctions.automorphicForms_le_kFiniteUniformModerateGrowth C
    (adelicSmoothFunctions.mem_automorphicForms.2 hf)

/-- **Automorphic forms are the functions of uniform moderate growth which are finite under the
centre** of the enveloping algebra, if `K_∞` is the maximal compact subgroup of a Cartan
decomposition of the real reductive group `∏_w G(K_w)`. -/
theorem mem_automorphicForms_iff_mem_uniformModerateGrowth_and_isCenterFinite
    (C : Lie.ReductiveCartanDatum I (∀ w, InfiniteLocalPoints K H w))
    (hC : C.fixedSubgroup = d.compactSubgroupAtInfinity) :
    f ∈ d.automorphicForms ↔ f ∈ d.uniformModerateGrowth ∧
      IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ w, InfiniteLocalPoints K H w)) f :=
  ⟨fun hf ↦ ⟨automorphicForms_le_uniformModerateGrowth C hC hf,
    (mem_automorphicForms.1 hf).centerFinite⟩,
    fun hf ↦ mem_automorphicForms_of_mem_uniformModerateGrowth hf.1 hf.2⟩

/-! ### Pullback along homomorphisms of algebraic groups -/

variable {H' : Type u} [CommRing H'] [HopfAlgebra K H'] [Algebra.Smooth K H']
  {d₁ : AutomorphicData K H'} {φ : H →ₐc[K] H'}

/-- **Pullback of functions invariant under a smaller group.** Let `G' → G` be a homomorphism of
smooth affine groups over `K` which maps the maximal compact subgroup `K'_w` of `G'(K_w)` into `K_w`
for every infinite place `w`, and let `Γ'` be a subgroup of `G(𝔸_K)` which contains the image of
`G'(K)`. If `f` is `K_∞`-finite and of uniform moderate growth for the group `Γ'`, then its pullback
to `G'(𝔸_K)` lies in `𝒯([G'])`. For instance `f` may be a constant term along a parabolic subgroup
which contains the image of `G'`. -/
theorem comapSmoothFunctions_mem_uniformModerateGrowth_of_forall_diagonal_mem
    {Γ' : Subgroup ((∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H)}
    (hφ : ∀ w, (d₁.compactSubgroup w).map (BialgHom.mapDomain φ) ≤ d.compactSubgroup w)
    (hΓ : ∀ γ : WithConv (H' →ₐ[K] K), infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H
      (diagonal (𝓞 K) K H (BialgHom.mapDomain φ γ)) ∈ Γ')
    (hf : f ∈ adelicSmoothFunctions.kFiniteUniformModerateGrowth I d.height Γ'
      d.compactSubgroupAtInfinity) :
    φ.comapSmoothFunctions f ∈ d₁.uniformModerateGrowth := by
  rw [uniformModerateGrowth_def, BialgHom.comapSmoothFunctions_def]
  refine adelicSmoothFunctions.comap_mem_kFiniteUniformModerateGrowth d.one_le_height ?_ ?_
    (rationalSubgroupOfInfinitePlacesFinite_le_comap hΓ) hf
  · simpa only [funext (φ.mapInfinitePoints_apply _), ContinuousMonoidHom.coe_mk] using
      d.hasModerateGrowth_height_mapDomain d₁ φ
  · rintro _ ⟨k, hk, rfl⟩
    exact d.mem_compactSubgroupAtInfinity.2 fun w ↦ (φ.mapInfinitePoints_apply k w).symm ▸
      hφ w (Subgroup.mem_map_of_mem _ (d₁.mem_compactSubgroupAtInfinity.1 hk w))

/-- **Pullback preserves uniform moderate growth.** Let `G' → G` be a homomorphism of smooth affine
groups over `K` which maps the maximal compact subgroup `K'_w` of `G'(K_w)` into `K_w` for every
infinite place `w`. Then the pullback to `G'(𝔸_K)` of a function in `𝒯([G])` lies in `𝒯([G'])`. By
`exists_forall_le_compactSubgroup` there are such subgroups `K_w` for all given `K'_w`. -/
theorem comapSmoothFunctions_mem_uniformModerateGrowth
    (hφ : ∀ w, (d₁.compactSubgroup w).map (BialgHom.mapDomain φ) ≤ d.compactSubgroup w)
    (hf : f ∈ d.uniformModerateGrowth) : φ.comapSmoothFunctions f ∈ d₁.uniformModerateGrowth :=
  comapSmoothFunctions_mem_uniformModerateGrowth_of_forall_diagonal_mem hφ
    (fun _ ↦ infinitePlacesFiniteContinuousMulEquiv_diagonal_mem _)
    (d.uniformModerateGrowth_def ▸ hf)

end TauCeti.AdelicPoints.AutomorphicData
