/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Adelic
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Smooth

/-!
# Constant terms on Levi subgroups

Let `G` be a smooth affine group over a number field `K`, let `P` be a closed subgroup of `G`, for
instance a parabolic subgroup, with unipotent radical `N`, and let `M → G` be a homomorphism whose
image lies in `P`, for instance the inclusion of a Levi subgroup of `P`. The constant term

  `f_P(g) = ∫_{N(K) \ N(𝔸_K)} f(n g) dn`

of a function `f` on `[G] = G(K) \ G(𝔸_K)` is left invariant under `N(𝔸_K) P(K)`, so its
restriction to `M(𝔸_K)` is a function on `[M] = M(K) \ M(𝔸_K)`. This file constructs the
restriction for smooth functions of finite level.

A homomorphism `M → G` is given by a homomorphism `φ : G → L` of Hopf algebras, where `M = Spec L`.
It has image in `P` when `φ` vanishes on the Hopf ideal which defines `P`.

## Main definitions

* `TauCeti.AdelicPoints.restrictedConstantTerm P φ`: the map `f ↦ f_P|_{M(𝔸_K)}` on smooth left
  `G(K)`-invariant functions.

## Main results

* `TauCeti.AdelicPoints.restrictedConstantTerm_apply`: the values.
* `TauCeti.AdelicPoints.restrictedConstantTerm_rightTranslate`,
  `TauCeti.AdelicPoints.restrictedConstantTerm_representation`: equivariance for `M(𝔸_K)` and for
  the enveloping algebra of the Lie algebra of `M`.
* `TauCeti.AdelicPoints.restrictedConstantTerm_mem_leftInvariant`: left invariance under `M(K)`.
* `TauCeti.AdelicPoints.constantTerm_eq_zero_iff_forall_restrictedConstantTerm_eq_zero`: if
  `G(𝔸_K) = N(𝔸_K) M(𝔸_K) S`, the constant term `f_P` vanishes if and only if the restricted
  constant terms of the right translates of `f` by the elements of `S` do.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4.
* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.10.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.CommHopfAlgCat
open scoped ContDiff Manifold NumberField.InfinitePlace.Completion TensorProduct

universe u

namespace TauCeti.AdelicPoints

open PointTopology TauCeti.UniversalEnvelopingAlgebra

variable {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}
  [Algebra.Smooth K G] {L : Type u} [CommRing L] [HopfAlgebra K L] [Algebra.Smooth K L]

local notation "I" => infinitePointsModel K G
local notation "Γ" => rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G
local notation "σ" => infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G

/-- **The constant term along `P`, restricted to a subgroup.** For a homomorphism `M → G` of affine
groups with coordinate homomorphism `φ`, this is the function `m ↦ f_P(m)` on `M(𝔸_K)`. It is used
when the image of `M` lies in `P`, for instance for a Levi subgroup `M` of `P`. -/
def restrictedConstantTerm (P : HopfIdeal K G) (φ : G →ₐc[K] L) :
    adelicSmoothFunctions.leftInvariant I Γ →ₗ[ℂ] smoothFunctions K L :=
  (comapSmoothFunctions φ).toLinearMap ∘ₗ
    adelicSmoothFunctions.constantTerm I Γ (unipotentRadicalPointsOfInfinitePlacesFinite P)

theorem restrictedConstantTerm_def (P : HopfIdeal K G) (φ : G →ₐc[K] L)
    (f : adelicSmoothFunctions.leftInvariant I Γ) :
    restrictedConstantTerm P φ f = comapSmoothFunctions φ
      (adelicSmoothFunctions.constantTerm I Γ (unipotentRadicalPointsOfInfinitePlacesFinite P) f) :=
  (rfl)

variable (P : HopfIdeal K G) (φ : G →ₐc[K] L)
  (f : adelicSmoothFunctions.leftInvariant (infinitePointsModel K G)
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G))

/-- The values of the restricted constant term are values of the constant term `f_P` of `f` as a
function on `G(𝔸_K)`. -/
@[simp]
theorem restrictedConstantTerm_apply (m : AdelicPoints (𝓞 K) K L) :
    (restrictedConstantTerm P φ f).val (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K L m) =
      constantTerm P (fun x ↦ f.val.val (σ x)) (BialgHom.mapDomain φ m) := by
  rw [restrictedConstantTerm_def, comapSmoothFunctions_apply,
    adelicSmoothFunctions.coe_constantTerm]
  exact constantTerm_unipotentRadicalPointsOfInfinitePlacesFinite P
    (adelicSmoothFunctions.continuous f.val).borel_measurable
    (fun γ hγ ↦ adelicSmoothFunctions.mem_leftInvariant_iff.1 f.property γ hγ.1) _

/-- **The restricted constant term is equivariant for `M(𝔸_K)`**: it intertwines right translation
by the image of `y` in `G(𝔸_K)` with right translation by `y`. -/
theorem restrictedConstantTerm_rightTranslate
    (y : (∀ w, InfiniteLocalPoints K L w) × FiniteAdelicPoints (𝓞 K) K L) :
    restrictedConstantTerm P φ ⟨adelicSmoothFunctions.rightTranslate I _ _
        (mapInfinitePlaces φ y.1, BialgHom.mapDomain φ y.2) f.val,
        adelicSmoothFunctions.rightTranslate_mem_leftInvariant f.property _⟩ =
      adelicSmoothFunctions.rightTranslate (infinitePointsModel K L) _ _ y
        (restrictedConstantTerm P φ f) := by
  rw [restrictedConstantTerm_def, ← adelicSmoothFunctions.rightTranslate_constantTerm,
    comapSmoothFunctions_rightTranslate, restrictedConstantTerm_def]

/-- The restricted constant terms of the right translates of `f` by all of `G(𝔸_K)` give the values
of `f_P` at all points of `G(𝔸_K)`. -/
theorem restrictedConstantTerm_rightTranslate_apply (g : AdelicPoints (𝓞 K) K G)
    (m : AdelicPoints (𝓞 K) K L) :
    (restrictedConstantTerm P φ ⟨adelicSmoothFunctions.rightTranslate I _ _ (σ g) f.val,
      adelicSmoothFunctions.rightTranslate_mem_leftInvariant f.property _⟩).val
        (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K L m) =
      constantTerm P (fun x ↦ f.val.val (σ x)) (BialgHom.mapDomain φ m * g) := by
  simp only [restrictedConstantTerm_apply,
    AutomorphicData.rightTranslate_infinitePlacesFiniteContinuousMulEquiv_apply, constantTerm_def]
  exact congrFun (Subgroup.constantTerm_comp_mul_right (diagonal (𝓞 K) K G).range
    (unipotentRadicalPoints P) (fun x ↦ f.val.val (σ x)) g) _

/-- **The restricted constant term is equivariant for the enveloping algebra of `M`**, which acts on
functions on `G(𝔸_K)` through the differential of `M → G`. -/
theorem restrictedConstantTerm_representation (u : UniversalEnvelopingAlgebra ℂ
    (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K L) (∀ w, InfiniteLocalPoints K L w))) :
    restrictedConstantTerm P φ ⟨representation ℂ _ (smoothFunctions K G)
        (UniversalEnvelopingAlgebra.map ℂ
          ((mapInfinitePlaces φ).groupLieAlgebraLieHom.baseChange ℂ) u) f.val,
        adelicSmoothFunctions.representation_mem_leftInvariant f.property _⟩ =
      representation ℂ _ (smoothFunctions K L) u (restrictedConstantTerm P φ f) := by
  rw [restrictedConstantTerm_def, ← adelicSmoothFunctions.representation_constantTerm,
    comapSmoothFunctions_def, adelicSmoothFunctions.comap_representation,
    restrictedConstantTerm_def, comapSmoothFunctions_def]

variable {P φ}

omit [Algebra.Smooth K G] [Algebra.Smooth K L] in
/-- A homomorphism `M → P` maps the rational points of `M` into the group generated by `N(𝔸_K)` and
the rational points of `G` normalising it. Constant terms along `P` are left invariant under this
group. -/
theorem infinitePlacesFiniteContinuousMulEquiv_diagonal_mapDomain_mem_sup (hφ : ∀ h ∈ P, φ h = 0)
    (γ : WithConv (L →ₐ[K] K)) :
    σ (diagonal (𝓞 K) K G (BialgHom.mapDomain φ γ)) ∈
      unipotentRadicalPointsOfInfinitePlacesFinite P ⊔
        Γ ⊓ Subgroup.normalizer (unipotentRadicalPointsOfInfinitePlacesFinite P : Set _) :=
  Subgroup.mem_sup_right ⟨infinitePlacesFiniteContinuousMulEquiv_diagonal_mem _,
    infinitePlacesFiniteContinuousMulEquiv_diagonal_mem_normalizer <|
      (mem_quotientPointsSubgroup_iff ..).2 fun h hh ↦ by simp [hφ h hh]⟩

/-- If `M` maps into `P`, the restricted constant term is left invariant under `M(K)`. -/
theorem restrictedConstantTerm_mem_leftInvariant (hφ : ∀ h ∈ P, φ h = 0) :
    restrictedConstantTerm P φ f ∈ adelicSmoothFunctions.leftInvariant (infinitePointsModel K L)
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K L) := by
  refine adelicSmoothFunctions.mem_leftInvariant_iff.2
    ((forall_mem_rationalSubgroupOfInfinitePlacesFinite_mul_eq_iff _).2 fun γ x ↦ ?_)
  rw [restrictedConstantTerm_def, comapSmoothFunctions_apply, comapSmoothFunctions_apply, map_mul,
    mapDomain_diagonal, map_mul]
  exact adelicSmoothFunctions.mem_leftInvariant_iff.1
    (adelicSmoothFunctions.constantTerm_mem_leftInvariant f) _
    (infinitePlacesFiniteContinuousMulEquiv_diagonal_mapDomain_mem_sup hφ γ) _

/-- **The constant term is determined by restricted constant terms.** Suppose that every element of
`G(𝔸_K)` is a product `n m k` with `n ∈ N(𝔸_K)`, `m` in the image of `M(𝔸_K)` and `k ∈ S`. For a
Levi subgroup `M` of a parabolic subgroup `P` of a reductive group this is the Iwasawa
decomposition, with `S` a suitable maximal compact subgroup. Then `f_P = 0` if and only if the
restricted constant terms of the translates of `f` by the elements of `S` vanish. -/
theorem constantTerm_eq_zero_iff_forall_restrictedConstantTerm_eq_zero
    {S : Set (AdelicPoints (𝓞 K) K G)}
    (hS : ∀ g, ∃ n ∈ unipotentRadicalPoints P, ∃ m, ∃ k ∈ S, n * (BialgHom.mapDomain φ m * k) = g) :
    constantTerm P (fun x ↦ f.val.val (σ x)) = 0 ↔
      ∀ k ∈ S, restrictedConstantTerm P φ ⟨adelicSmoothFunctions.rightTranslate I _ _ (σ k) f.val,
        adelicSmoothFunctions.rightTranslate_mem_leftInvariant f.property _⟩ = 0 := by
  have hf : Continuous fun x ↦ f.val.val (σ x) :=
    (adelicSmoothFunctions.continuous f.val).comp (map_continuous σ)
  have hinv := (forall_mem_rationalSubgroupOfInfinitePlacesFinite_mul_eq_iff f.val.val).1
    (adelicSmoothFunctions.mem_leftInvariant_iff.1 f.property)
  refine ⟨fun h k _ ↦ Subtype.ext (funext fun x ↦ ?_), fun h ↦ funext fun g ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K L).surjective x
    rw [restrictedConstantTerm_rightTranslate_apply, h]
    simp
  · obtain ⟨n, hn, m, k, hk, rfl⟩ := hS g
    rw [constantTerm_mul_left_of_mem_unipotentRadicalPoints P hf.borel_measurable
      (fun γ _ ↦ hinv γ) hn, ← restrictedConstantTerm_rightTranslate_apply, h k hk]
    simp

end TauCeti.AdelicPoints
