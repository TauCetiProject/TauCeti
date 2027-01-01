/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.RepresentationTheory.Automorphic.KFinite
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Basic
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.RepresentationTheory.Automorphic.SmoothForm.KFinite
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Comap

/-!
# Functions of uniform moderate growth on the adelic points of a smooth affine group

Let `G = Spec H` be a smooth affine group over a number field `K`, and let `K_∞ = ∏_w K_w` be a
product of maximal compact subgroups of the groups `G(K_w)`, over the infinite places `w`. The space
`𝒯([G])` of functions of *uniform moderate growth* on `[G] = G(K) \ G(𝔸_K)` consists of the smooth
functions of finite level which are right `K_∞`-finite and for which there is one exponent `N` such
that all derivatives `R(u) f`, for `u` in the complex enveloping algebra, are `O(‖g‖ ^ N)`. Without
the condition of `K_∞`-finiteness this is the space of Beuzart-Plessis, Chaudouard and Zydor, which
is `TauCeti.adelicSmoothFunctions.uniformModerateGrowth`.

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
  along a homomorphism `G' → G`, such as restriction to a closed subgroup.
* `TauCeti.AdelicPoints.AutomorphicData.automorphicForms_le_uniformModerateGrowth`,
  `TauCeti.AdelicPoints.AutomorphicData.mem_automorphicForms_iff_mem_uniformModerateGrowth_and_isCenterFinite`:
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
  (adelicSmoothFunctions.kFiniteFunctions I (FiniteAdelicPoints (𝓞 K) K H)
    d.compactSubgroupAtInfinity.subtype).toSubmodule ⊓
      adelicSmoothFunctions.uniformModerateGrowth I d.height Γ

theorem uniformModerateGrowth_def :
    d.uniformModerateGrowth =
      (adelicSmoothFunctions.kFiniteFunctions I (FiniteAdelicPoints (𝓞 K) K H)
        d.compactSubgroupAtInfinity.subtype).toSubmodule ⊓
          adelicSmoothFunctions.uniformModerateGrowth I d.height Γ :=
  (rfl)

variable {d d'} {f : smoothFunctions K H}

/-- A function lies in `𝒯([G])` when it is `K_∞`-finite and of uniform moderate growth in the sense
of `TauCeti.adelicSmoothFunctions.uniformModerateGrowth`. -/
theorem mem_uniformModerateGrowth :
    f ∈ d.uniformModerateGrowth ↔
      Representation.IsGFinite
        ((R).comp ((MonoidHom.inl _ _).comp d.compactSubgroupAtInfinity.subtype)) f ∧
      f ∈ adelicSmoothFunctions.uniformModerateGrowth I d.height Γ := by
  rw [uniformModerateGrowth_def, Submodule.mem_inf, LieSubmodule.mem_toSubmodule,
    adelicSmoothFunctions.mem_kFiniteFunctions]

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
  let _ := asModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ w, InfiniteLocalPoints K H w))
    (smoothFunctions K H)
  -- the `K_∞`-finite functions are a Lie submodule, hence stable under the enveloping algebra
  obtain ⟨hK, hf⟩ := mem_uniformModerateGrowth.1 hf
  have h := (lieSubmoduleOrderIsoAsModule ℂ _ (smoothFunctions K H) _).smul_mem u
    ((mem_lieSubmoduleOrderIsoAsModule ..).2 (adelicSmoothFunctions.mem_kFiniteFunctions.2 hK))
  rw [asModule_smul_def, mem_lieSubmoduleOrderIsoAsModule,
    adelicSmoothFunctions.mem_kFiniteFunctions] at h
  exact mem_uniformModerateGrowth.2
    ⟨h, adelicSmoothFunctions.representation_mem_uniformModerateGrowth hf u⟩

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
  mem_automorphicForms.2 ⟨mem_leftInvariant_of_mem_uniformModerateGrowth hf,
    (mem_uniformModerateGrowth.1 hf).1, hZ, by
      simpa using hasModerateGrowth_representation_of_mem_uniformModerateGrowth hf 1⟩

/-- The constant functions have uniform moderate growth. -/
@[simp]
theorem algebraMap_mem_uniformModerateGrowth (c : ℂ) :
    algebraMap ℂ (smoothFunctions K H) c ∈ d.uniformModerateGrowth := by
  refine mem_uniformModerateGrowth.2
    ⟨?_, adelicSmoothFunctions.algebraMap_mem_uniformModerateGrowth c⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact (mem_automorphicForms.1 (one_mem_automorphicForms (d := d))).compactFinite.smul c

/-- The constant function one has uniform moderate growth. -/
@[simp]
theorem one_mem_uniformModerateGrowth : 1 ∈ d.uniformModerateGrowth := by
  simpa using algebraMap_mem_uniformModerateGrowth (d := d) 1

/-! ### Right translation -/

/-- Right translation by `y` carries the functions of uniform moderate growth for `(K_w)` to those
for `(y_w K_w y_w⁻¹)`. -/
private theorem rightTranslate_mem_uniformModerateGrowth_of_conj
    (y : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H)
    (h : d'.compactSubgroupAtInfinity = MulAut.conj y.1 • d.compactSubgroupAtInfinity)
    (hf : f ∈ d.uniformModerateGrowth) : R y f ∈ d'.uniformModerateGrowth := by
  obtain ⟨hK, hf⟩ := mem_uniformModerateGrowth.1 hf
  refine mem_uniformModerateGrowth.2 ⟨?_, ?_⟩
  · -- `R(k) R(y) f = R(y) R(y⁻¹ k y) f`, and `y⁻¹ k y` lies in `K_∞`
    let e : d'.compactSubgroupAtInfinity →* d.compactSubgroupAtInfinity :=
      ((MulAut.conj y.1⁻¹).toMonoidHom.comp d'.compactSubgroupAtInfinity.subtype).codRestrict _
        fun k ↦ by
          simpa [h, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] using k.property
    have he (k) : y * ((e k : ∀ w, InfiniteLocalPoints K H w), 1) = (k.val, 1) * y :=
      Prod.ext (by simp [e, mul_assoc]) (by simp)
    refine (hK.comp e).map ((R y).intertwiningMap_of_isIntertwiningMap _ _ fun k g ↦ ?_)
    simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, Subgroup.subtype_apply,
      adelicSmoothFunctions.rightTranslate_rightTranslate, he]
  · exact adelicSmoothFunctions.uniformModerateGrowth_le_of_hasModerateGrowth d.one_le_height
      (d'.hasModerateGrowth_height d) <|
        adelicSmoothFunctions.rightTranslate_mem_uniformModerateGrowth d.one_le_height y
          (d.hasModerateGrowth_height_mul_right y) hf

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
  refine le_antisymm ?_ fun f hf ↦ ⟨R y⁻¹ f,
    rightTranslate_mem_uniformModerateGrowth_of_conj y⁻¹ ?_ hf, Representation.self_inv_apply _ y f⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact rightTranslate_mem_uniformModerateGrowth_of_conj y hK hf
  · rw [hK, Prod.fst_inv, map_inv, inv_smul_smul]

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
      Set (∀ w, InfiniteLocalPoints K H w))).subtype.prodMap (MonoidHom.id _))) where
  toSubmodule := d.uniformModerateGrowth
  apply_mem_toSubmodule y _ hf := rightTranslate_mem_uniformModerateGrowth_of_conj _
    (Subgroup.mem_normalizer_iff_map_conj_eq.mp y.1.property).symm hf

@[simp]
theorem uniformModerateGrowthSubrepresentation_toSubmodule :
    d.uniformModerateGrowthSubrepresentation.toSubmodule = d.uniformModerateGrowth :=
  (rfl)

@[simp]
theorem mem_uniformModerateGrowthSubrepresentation :
    f ∈ d.uniformModerateGrowthSubrepresentation ↔ f ∈ d.uniformModerateGrowth := by
  rw [← Subrepresentation.mem_toSubmodule, uniformModerateGrowthSubrepresentation_toSubmodule]

/-- The action of `G(𝔸_{K,f})` on `𝒯([G])` is smooth: every function is fixed by an open subgroup
of the finite adelic points. -/
instance isSmooth_uniformModerateGrowthSubrepresentation :
    Representation.IsSmooth (d.uniformModerateGrowthSubrepresentation.toRepresentation.comp
      (MonoidHom.inr (Subgroup.normalizer (d.compactSubgroupAtInfinity :
        Set (∀ w, InfiniteLocalPoints K H w))) (FiniteAdelicPoints (𝓞 K) K H))) := by
  refine Representation.IsSmooth.of_injective
    (σ := adelicSmoothFunctions.finiteRightTranslate I (∀ w, InfiniteLocalPoints K H w)
      (FiniteAdelicPoints (𝓞 K) K H))
    ⟨d.uniformModerateGrowthSubrepresentation.toSubmodule.subtype, fun t ↦
      LinearMap.ext fun v ↦ ?_⟩ (Submodule.injective_subtype _)
  simp [Subrepresentation.coe_toRepresentation_apply,
    ← adelicSmoothFunctions.rightTranslate_one_mk]

/-! ### Automorphic forms -/

/-- **Automorphic forms have uniform moderate growth**, if `K_∞` is the maximal compact subgroup of
a Cartan decomposition of the real reductive group `∏_w G(K_w)`. -/
theorem automorphicForms_le_uniformModerateGrowth
    (C : Lie.ReductiveCartanDatum I (∀ w, InfiniteLocalPoints K H w))
    (hC : C.fixedSubgroup = d.compactSubgroupAtInfinity) :
    d.automorphicForms ≤ d.uniformModerateGrowth := fun f hf ↦ by
  have hf := mem_automorphicForms.1 hf
  refine mem_uniformModerateGrowth.2 ⟨hf.compactFinite, ?_⟩
  rw [← hC, ← coe_groupHeight] at hf
  rw [← coe_groupHeight]
  exact (adelicSmoothFunctions.mem_smoothAutomorphicForms.1
    ((adelicSmoothFunctions.isAutomorphicForm_iff_mem_smoothAutomorphicForms_and_isGFinite C).1
      hf).1).1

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
    (hK : Representation.IsGFinite
      ((R).comp ((MonoidHom.inl _ _).comp d.compactSubgroupAtInfinity.subtype)) f)
    (hf : f ∈ adelicSmoothFunctions.uniformModerateGrowth I d.height Γ') :
    comapSmoothFunctions φ f ∈ d₁.uniformModerateGrowth := by
  have hmap (x : ∀ w, InfiniteLocalPoints K H' w) :
      mapInfinitePlaces φ x = fun w ↦ BialgHom.mapDomain φ (x w) :=
    funext fun w ↦ mapInfinitePlaces_apply φ x w
  refine mem_uniformModerateGrowth.2 ⟨?_, ?_⟩
  · let ι : d₁.compactSubgroupAtInfinity →* d.compactSubgroupAtInfinity :=
      ((mapInfinitePlaces φ).toMonoidHom.comp d₁.compactSubgroupAtInfinity.subtype).codRestrict _
        fun k ↦ d.mem_compactSubgroupAtInfinity.2 fun w ↦ (mapInfinitePlaces_apply φ k w).symm ▸
          hφ w (Subgroup.mem_map_of_mem _ (d₁.mem_compactSubgroupAtInfinity.1 k.property w))
    have hι (k) : ((ι k : ∀ w, InfiniteLocalPoints K H w), (1 : FiniteAdelicPoints (𝓞 K) K H)) =
        (mapInfinitePlaces φ k.val, BialgHom.mapDomain φ 1) :=
      Prod.ext (by simp [ι]) (map_one _).symm
    refine (hK.comp ι).map ((comapSmoothFunctions φ).toLinearMap.intertwiningMap_of_isIntertwiningMap
      _ _ fun k g ↦ ?_)
    simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, Subgroup.subtype_apply, hι,
      AlgHom.toLinearMap_apply]
    exact comapSmoothFunctions_rightTranslate φ (k.val, 1) g
  · rw [comapSmoothFunctions_def]
    refine adelicSmoothFunctions.comap_mem_uniformModerateGrowth d.one_le_height ?_ ?_ hf
    · simp only [hmap]
      exact d.hasModerateGrowth_height_mapDomain d₁ φ
    · rw [rationalSubgroupOfInfinitePlacesFinite_def]
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := hΓ γ
      rwa [← mapDomain_diagonal, infinitePlacesFiniteContinuousMulEquiv_mapDomain, ← hmap] at h

/-- **Pullback preserves uniform moderate growth.** Let `G' → G` be a homomorphism of smooth affine
groups over `K` which maps the maximal compact subgroup `K'_w` of `G'(K_w)` into `K_w` for every
infinite place `w`. Then the pullback to `G'(𝔸_K)` of a function in `𝒯([G])` lies in `𝒯([G'])`. By
`exists_forall_map_compactSubgroup_le` there are such subgroups `K_w` for all given `K'_w`. -/
theorem comapSmoothFunctions_mem_uniformModerateGrowth
    (hφ : ∀ w, (d₁.compactSubgroup w).map (BialgHom.mapDomain φ) ≤ d.compactSubgroup w)
    (hf : f ∈ d.uniformModerateGrowth) : comapSmoothFunctions φ f ∈ d₁.uniformModerateGrowth :=
  comapSmoothFunctions_mem_uniformModerateGrowth_of_forall_diagonal_mem hφ
    (fun _ ↦ infinitePlacesFiniteContinuousMulEquiv_diagonal_mem _)
    (mem_uniformModerateGrowth.1 hf).1 (mem_uniformModerateGrowth.1 hf).2

end TauCeti.AdelicPoints.AutomorphicData
