/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.EquivariantHom.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalBasis
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.CyclicQuotient
public import TauCeti.Geometry.RingedSpace.SheafedSpace.Pushforward

import TauCeti.Algebra.Module.LinearMap.Semilinear.Conj
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.Topology.Category.TopCat.CyclicQuotient

/-!
# Equivariant maps on the quotient of a ringed space by an automorphism

Let `φ` be an endomorphism of a ringed space `X`, let `q : X ⟶ Z` be a morphism with `q ∘ φ = q`,
let `c : L →+* 𝒪_X(X)` be a ring homomorphism and let `σ` be an automorphism of `L`. An `L`-module
`M` with a `σ`-semilinear endomorphism `F` defines the sheaf of `𝒪_Z`-modules of equivariant maps
(`TauCeti.SheafOfModules.equivariantHomSheaf`), whose sections over `U` are the `L`-linear maps
`g : M → 𝒪_X(q⁻¹ U)` with `φ (g m) = g (F m)`. Suppose that `F` is bijective, that `q` is the
quotient by `φ`, a coequalizer of `𝟙 X` and `φ`, and that every point of `X` lies in a wandering
open.

* Suppose that `φ` is an automorphism and that `φ ∘ c = c ∘ σ`. Over the image `U` of a wandering
  open `V` of `X`, an equivariant map is then determined by its restriction to `V`, which can be an
  arbitrary `L`-linear map `M → 𝒪_X(V)`. Hence a finite basis of `M` gives local bases of the sheaf
  of equivariant maps, so this sheaf is finite locally free, of the rank of `M`, if `M` is finite
  free. This is descent along `q` of finite free modules with a semilinear Frobenius.
* Restriction along the inclusion of a direct summand `M' → M` with `F M' = M'` is an epimorphism of
  sheaves, although the complement need not be stable under `F`. For this, `φ` need only be a
  homeomorphism on points, `q` need only be the quotient on points, and `c` can be arbitrary.

As in `TauCeti.Geometry.RingedSpace.PresheafedSpace.CyclicQuotient`, the colimit property of `q` is
a hypothesis, so the results apply to every construction of the quotient.

## Main definitions

* `TauCeti.SheafOfModules.quotientEquivariantHomSheaf`: the sheaf of equivariant maps on `Z`.
* `TauCeti.SheafOfModules.equivariantHomSheafRestrict`: the restriction of equivariant maps over `U`
  to an open `V ⊆ q⁻¹ U`.

## Main results

* `TauCeti.SheafOfModules.bijective_equivariantHomSheafRestrict`: restriction to a wandering open
  `V` is a bijection from the equivariant maps over an open whose preimage is the union of the
  translates of `V` to the semilinear maps `M → 𝒪_X(V)`.
* `TauCeti.SheafOfModules.exists_isLocalBasis_quotientEquivariantHomSheaf`: a finite basis of `M`
  gives a local basis over the image of a wandering open.
* `TauCeti.SheafOfModules.isFiniteLocallyFree_quotientEquivariantHomSheaf`: the sheaf of equivariant
  maps is finite locally free if `M` is finite free.
* `TauCeti.SheafOfModules.epi_equivariantHomSheafMap`: the morphism induced by an intertwining map
  with a linear retraction is an epimorphism.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §II.2, where vector bundles on the
  Fargues–Fontaine curve are obtained from isocrystals in this way.
* The restriction to opens of `X` and its naturality, `equivariantHomSheafRestrict` and
  `map_equivariantHomSheafRestrict`, are modelled on `TauCeti.SheafOfModules.eigensheafRestrict` and
  `TauCeti.SheafOfModules.map_eigensheafRestrict` in
  `TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.CyclicQuotient`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.SheafedSpace CategoryTheory CategoryTheory.Limits Opposite
  TopologicalSpace Topology

namespace TauCeti

universe v w

noncomputable section

namespace SheafOfModules

open _root_.SheafOfModules (IsLocalBasis isLocalBasis_iff)

variable {X Z : SheafedSpace.{_, _, v} CommRingCat.{v}} {φ : X ⟶ X} {q : X ⟶ Z}
  {w : 𝟙 X.toPresheafedSpace ≫ q.hom = φ.hom ≫ q.hom}

/-! ### Restriction to opens of the covering space -/

section Restrict

variable {L : Type w} [Semiring L] (c : L →+* (pushforwardSheaf q).obj.obj (op ⊤))
  {M : Type v} [AddCommMonoid M] [Module L M] {σ : L →+* L} {F : M →ₛₗ[σ] M}
  {U : Opens Z} {V : Opens X}

variable (w F) in
/-- The sheaf of `𝒪_Z`-modules of equivariant maps, for the endomorphism of `q_* 𝒪_X` given by an
endomorphism `φ` of `X` over `Z`: its sections over `U` are the `L`-linear maps
`g : M → 𝒪_X(q⁻¹ U)` with `φ (g m) = g (F m)`. -/
abbrev quotientEquivariantHomSheaf : _root_.SheafOfModules.{v} (ringCatSheaf Z.sheaf) :=
  equivariantHomSheaf.{v} isTerminalTop c (sheafMap q) (pushforwardSheafEnd w)
    (sheafMap_comp_pushforwardSheafEnd w) F

variable (w F) in
/-- **Restriction of equivariant maps to an open `V` of `X`** lying over an open `U` of `Z`. It is
semilinear over the pullback of functions `𝒪_Z(U) → 𝒪_X(V)`. -/
def equivariantHomSheafRestrict (hVU : V ≤ (Opens.map q.hom.base).obj U) :
    (quotientEquivariantHomSheaf w c F).val.obj (op U)
      →ₛₗ[(q.hom.appLE U V hVU).hom]
        M →ₛₗ[coefficientHom (B := ⟨X.presheaf, X.IsSheaf⟩) isTerminalTop c (op V)]
          X.presheaf.obj (op V) where
  toFun g :=
    { toFun m := pushforwardSheafRestrict q hVU (equivariantHomSheaf.coe.{v} g m)
      map_add' := by simp
      map_smul' a m := by simp }
  map_add' g g' := LinearMap.ext fun m ↦ by simp [equivariantHomSheaf.coe_add.{v, v, v}]
  map_smul' r g := LinearMap.ext fun m ↦ by simp [equivariantHomSheaf.coe_smul.{v, v, v}]

variable {c}

@[simp]
theorem equivariantHomSheafRestrict_apply_apply (hVU : V ≤ (Opens.map q.hom.base).obj U)
    (g : (quotientEquivariantHomSheaf w c F).val.obj (op U)) (m : M) :
    equivariantHomSheafRestrict w c F hVU g m =
      pushforwardSheafRestrict q hVU (equivariantHomSheaf.coe.{v} g m) :=
  (rfl)

/-- Restriction of equivariant maps to opens of `X` is compatible with shrinking both opens. -/
theorem map_equivariantHomSheafRestrict {U' : Opens Z} {V' : Opens X}
    (hVU : V ≤ (Opens.map q.hom.base).obj U) (hVU' : V' ≤ (Opens.map q.hom.base).obj U')
    (i : U' ⟶ U) (j : V' ⟶ V)
    (g : (quotientEquivariantHomSheaf w c F).val.obj (op U)) (m : M) :
    X.presheaf.map j.op (equivariantHomSheafRestrict w c F hVU g m) =
      equivariantHomSheafRestrict w c F hVU'
        ((quotientEquivariantHomSheaf w c F).val.map i.op g) m := by
  rw [equivariantHomSheafRestrict_apply_apply, map_pushforwardSheafRestrict hVU hVU' i j]
  -- `rw` cannot be used on the right, where the restriction maps of the sheaf take values in a
  -- restriction of scalars of the module of sections
  exact ((equivariantHomSheafRestrict_apply_apply hVU' _ m).trans <|
    congrArg (pushforwardSheafRestrict q hVU') (equivariantHomSheaf.coe_map_apply.{v} _ g m)).symm

/-- The morphism of sheaves given by composition with a linear map `f` is composition with `f` after
restriction to an open of `X`. -/
theorem equivariantHomSheafRestrict_equivariantHomSheafMap_app {M' : Type v} [AddCommMonoid M']
    [Module L M'] {F' : M' →ₛₗ[σ] M'} (f : M' →ₗ[L] M) (hf : ∀ m, f (F' m) = F (f m))
    (hVU : V ≤ (Opens.map q.hom.base).obj U)
    (g : (quotientEquivariantHomSheaf w c F).val.obj (op U)) :
    equivariantHomSheafRestrict w c F' hVU ((equivariantHomSheafMap.{v} isTerminalTop c (sheafMap q)
        (pushforwardSheafEnd w) (sheafMap_comp_pushforwardSheafEnd w) f hf).val.app (op U) g) =
      (equivariantHomSheafRestrict w c F hVU g).comp f :=
  LinearMap.ext fun m ↦ (equivariantHomSheafRestrict_apply_apply hVU _ m).trans
    congr(pushforwardSheafRestrict q hVU ($(coe_equivariantHomSheafMap_app.{v} f hf g) m))

variable [IsIso φ] {e : X ≃ₜ X}

variable (w) in
/-- A family of functions on a wandering open `V`, indexed by a type with a permutation, extends
uniquely to an equivariant family of functions on the union of the translates of `V`. -/
private theorem existsUnique_pushforwardSheafEnd_eq_and_restrict_eq (he : ⇑φ.hom.base = e)
    (hV : IsWanderingOpen e V) (hVU : V ≤ (Opens.map q.hom.base).obj U)
    (hU : ((Opens.map q.hom.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) {N : Type*} (G : N ≃ N)
    (g : N → X.presheaf.obj (op V)) :
    ∃! s : N → (pushforwardSheaf q).obj.obj (op U),
      (∀ n, (pushforwardSheafEnd w).hom.app (op U) (s n) = s (G n)) ∧
        ∀ n, pushforwardSheafRestrict q hVU (s n) = g n := by
  simp only [pushforwardSheafEnd_hom_app, pushforwardSheafRestrict_apply]
  -- the forgetful functor to types sends a ring homomorphism to its underlying function
  exact PresheafedSpace.existsUnique_appLE_eq_apply_and_map_eq_of_isWanderingOpen
    (CategoryTheory.forget CommRingCat.{v})
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp' _ _).mp X.IsSheaf) he hV hU hVU _ G g

/-- **Equivariant maps over the image of a wandering open.** Let `V` be a wandering open of `X` and
`U` an open of `Z` whose preimage in `X` is the union of the translates of `V` by the integer powers
of `φ`, for instance the image of `V` if `q` is the quotient by `φ` on points. If `φ` is an
automorphism of `X`, and `F` is bijective and semilinear for an automorphism `σ` of `L` through
which `φ` acts on the coefficients, then restriction to `V` is a bijection from the equivariant maps
over `U` to all semilinear maps `M → 𝒪_X(V)`. -/
theorem bijective_equivariantHomSheafRestrict {σ : L ≃+* L} {F : M →ₛₗ[(σ : L →+* L)] M}
    (hc : ∀ a, (pushforwardSheafEnd w).hom.app (op ⊤) (c a) = c (σ a))
    (hF : Function.Bijective F) (he : ⇑φ.hom.base = e)
    (hV : IsWanderingOpen e V) (hVU : V ≤ (Opens.map q.hom.base).obj U)
    (hU : ((Opens.map q.hom.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) :
    Function.Bijective (equivariantHomSheafRestrict w c F hVU) := by
  let F' := Equiv.ofBijective F hF
  refine ⟨fun g g' h ↦ equivariantHomSheaf.ext.{v} <| LinearMap.ext fun m ↦ congrFun
    ((existsUnique_pushforwardSheafEnd_eq_and_restrict_eq w he hV hVU hU F'
      fun m ↦ equivariantHomSheafRestrict w c F hVU g' m).unique
        ⟨equivariantHomSheaf.app_coe_apply.{v} g, fun m ↦ congr($h m)⟩
        ⟨equivariantHomSheaf.app_coe_apply.{v} g', fun _ ↦ rfl⟩) m, fun g ↦ ?_⟩
  obtain ⟨s, hs, hsg⟩ :=
    (existsUnique_pushforwardSheafEnd_eq_and_restrict_eq w he hV hVU hU F' g).exists
  -- the extension of a semilinear map is semilinear, by uniqueness of the extensions of the
  -- families `(m, m') ↦ g (m + m')` and `(a, m) ↦ g (a • m)`
  have hadd := (existsUnique_pushforwardSheafEnd_eq_and_restrict_eq w he hV hVU hU
      (F'.prodCongr F') fun p ↦ g (p.1 + p.2)).unique
    (y₁ := fun p ↦ s (p.1 + p.2)) (y₂ := fun p ↦ s p.1 + s p.2)
    ⟨fun p ↦ (hs _).trans (congrArg s (map_add F _ _)), fun p ↦ hsg _⟩
    ⟨fun p ↦ (map_add _ _ _).trans congr($(hs _) + $(hs _)), fun p ↦ by
      rw [map_add, hsg, hsg, map_add]⟩
  have hsmul := (existsUnique_pushforwardSheafEnd_eq_and_restrict_eq w he hV hVU hU
      (σ.toEquiv.prodCongr F') fun p ↦ g (p.1 • p.2)).unique
    (y₁ := fun p ↦ s (p.1 • p.2))
    (y₂ := fun p ↦ coefficientHom isTerminalTop c (op U) p.1 * s p.2)
    ⟨fun p ↦ (hs _).trans (congrArg s (map_smulₛₗ F _ _)), fun p ↦ hsg _⟩
    ⟨fun p ↦ (map_mul _ _ _).trans
      congr($(app_coefficientHom isTerminalTop hc (op U) p.1) * $(hs _)), fun p ↦ by
      rw [map_mul, hsg, pushforwardSheafRestrict_coefficientHom, map_smulₛₗ, smul_eq_mul]⟩
  exact ⟨equivariantHomSheaf.mk.{v}
    { toFun := s
      map_add' m m' := congrFun hadd (m, m')
      map_smul' a m := congrFun hsmul (a, m) } hs, LinearMap.ext fun m ↦ by
    rw [equivariantHomSheafRestrict_apply_apply, equivariantHomSheaf.coe_mk.{v}]
    exact hsg m⟩

end Restrict

/-! ### Local bases -/

section Local

variable (hq : IsColimit (Cofork.ofπ q.hom w)) [IsIso φ] {e : X ≃ₜ X}
  {L : Type w} [Semiring L] {c : L →+* (pushforwardSheaf q).obj.obj (op ⊤)} {σ : L ≃+* L}
  {M : Type v} [AddCommMonoid M] [Module L M] {F : M →ₛₗ[(σ : L →+* L)] M}
include hq

/-- **Local bases of the sheaf of equivariant maps.** Let `U` be the image of a wandering open `V`
of `X` in the quotient `Z` of `X` by an automorphism `φ`. If `F` is bijective and `φ` acts on the coefficients through `σ`, then a
finite basis `b` of `M` gives a local basis over `U` of the sheaf of equivariant maps out of `M`:
its members restrict to the coordinate functions of `b` on `V`. -/
theorem exists_isLocalBasis_quotientEquivariantHomSheaf
    (hc : ∀ a, (pushforwardSheafEnd w).hom.app (op ⊤) (c a) = c (σ a))
    (hF : Function.Bijective F) (he : ⇑φ.hom.base = e)
    {V : Opens X} (hV : IsWanderingOpen e V) {U : Opens Z}
    (hVU : q.hom.base '' V = U) {I : Type*} [Fintype I] (b : Module.Basis I L M) :
    ∃ s : I → (quotientEquivariantHomSheaf w c F).val.obj (op U),
      IsLocalBasis (C := Opens Z) (R := Z.sheaf) _ s ∧ ∀ i m,
        equivariantHomSheafRestrict w c F (Set.image_subset_iff.mp hVU.le) (s i) m =
          coefficientHom (B := ⟨X.presheaf, X.IsSheaf⟩) isTerminalTop c (op V) (b.repr m i) := by
  have hpre {V : Opens X} {U : Opens Z} (h : q.hom.base '' V = U) :
      ((Opens.map q.hom.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V :=
    TopCat.preimage_eq_iUnion_preimage_zpow_of_isColimit_cyclicQuotient
      (isColimitCoforkMapOfIsColimit (PresheafedSpace.forget _) w hq) he
      (Set.image_subset_iff.mp h.le) h.ge
  classical
  -- the sections with the coordinate functions of `b` as restrictions
  choose s hs using fun i ↦ (bijective_equivariantHomSheafRestrict hc hF he hV
    (Set.image_subset_iff.mp hVU.le) (hpre hVU)).surjective
      ((coefficientHom (B := ⟨X.presheaf, X.IsSheaf⟩) isTerminalTop c
        (op V)).toSemilinearMap.comp (b.coord i))
  refine ⟨s, (isLocalBasis_iff (C := Opens Z) (R := Z.sheaf)).mpr fun W f ↦ ?_,
    fun i m ↦ congr($(hs i) m)⟩
  -- over `W ≤ U`, the image of `V ∩ q⁻¹ W`
  let V' : Opens X := V ⊓ (Opens.map q.hom.base).obj W
  have hV'W : q.hom.base '' V' = W := by
    refine (Set.image_inter_preimage _ _ _).trans ?_
    rw [hVU]
    exact Set.inter_eq_right.mpr f.le
  have hV'q := Set.image_subset_iff.mp hV'W.le
  have hV' : IsWanderingOpen e V' := hV.mono V'.isOpen Set.inter_subset_left
  have hθ : Function.Bijective (q.hom.appLE W V' hV'q) :=
    have := PresheafedSpace.isIso_appLE_of_isWanderingOpen hq X.IsSheaf he hV' hV'q hV'W.ge
    (ConcreteCategory.isIso_iff_bijective _).mp this
  -- the equivariant maps over `W` in the coordinates of `b`, as functions on `V'`
  let ρ : (quotientEquivariantHomSheaf w c F).val.obj (op W)
      →ₛₗ[(q.hom.appLE W V' hV'q).hom] I → X.presheaf.obj (op V') :=
    (b.semilinearMapEquivFun (X.presheaf.obj (op V'))
      (coefficientHom (B := ⟨X.presheaf, X.IsSheaf⟩) isTerminalTop c (op V'))).toLinearMap.comp
        (equivariantHomSheafRestrict w c F hV'q)
  have hρ : Function.Bijective ρ := (LinearEquiv.bijective _).comp
    (bijective_equivariantHomSheafRestrict hc hF he hV' hV'q (hpre hV'W))
  have ht (i : I) : ρ ((quotientEquivariantHomSheaf w c F).val.map f.op (s i)) = Pi.single i 1 := by
    ext j
    refine (b.semilinearMapEquivFun_apply _ _ _ j).trans ?_
    rw [← map_equivariantHomSheafRestrict (Set.image_subset_iff.mp hVU.le) hV'q f
      (homOfLE inf_le_left), hs, LinearMap.comp_apply, RingHom.coe_toSemilinearMap]
    refine (map_coefficientHom (B := ⟨X.presheaf, X.IsSheaf⟩) isTerminalTop c _ _).trans ?_
    obtain rfl | hij := eq_or_ne i j
    · simp
    · simp [hij, hij.symm]
  -- the coordinates of a linear combination are the pullbacks of the coefficients
  have h := funext fun a ↦ (congrArg ρ (Fintype.linearCombination_apply ..)).trans
    (LinearMap.map_sum_smul_eq_of_eq_single ρ ht a)
  exact (Function.Bijective.of_comp_iff' hρ _).mp ((congrArg Function.Bijective h).mpr hθ.comp_left)

/-- **The sheaf of equivariant maps is finite locally free** if `φ` is an automorphism of `X` for
which every point lies in a wandering open, `q : X ⟶ Z` is the quotient by `φ`, `M` is finite free,
`F` is bijective, and `φ` acts on the coefficients through `σ`. -/
theorem isFiniteLocallyFree_quotientEquivariantHomSheaf [Module.Free L M] [Module.Finite L M]
    (hc : ∀ a, (pushforwardSheafEnd w).hom.app (op ⊤) (c a) = c (σ a))
    (hF : Function.Bijective F)
    (hφ : nonwanderingSet φ.hom.base = ∅) :
    _root_.SheafOfModules.isFiniteLocallyFree (ringCatSheaf Z.sheaf)
      (quotientEquivariantHomSheaf w c F) := by
  -- the homeomorphism underlying `φ`, whose underlying function is `φ.hom.base` by definition
  let e : X ≃ₜ X := TopCat.homeoOfIso (asIso φ.hom.base)
  have he : ⇑φ.hom.base = e := rfl
  refine (_root_.SheafOfModules.isFiniteLocallyFree_iff_forall_exists_isLocalBasis _).mpr fun z ↦ ?_
  obtain ⟨V, U, hV, hz, -, hVU, -⟩ := TopCat.exists_isWanderingOpen_of_isColimit_cyclicQuotient
    (isColimitCoforkMapOfIsColimit (PresheafedSpace.forget _) w hq) he hφ (Opens.mem_top z)
  obtain ⟨s, hs, -⟩ := exists_isLocalBasis_quotientEquivariantHomSheaf hq hc hF he hV hVU
    (Module.Free.chooseBasis L M)
  exact ⟨U, hz, _, _, s, hs⟩

end Local

/-! ### Local surjectivity -/

section Epi

variable {e : X ≃ₜ X} {L : Type w} [Semiring L] {c : L →+* (pushforwardSheaf q).obj.obj (op ⊤)}
  {σ : L ≃+* L} {M M' : Type v} [AddCommMonoid M] [Module L M] [AddCommMonoid M'] [Module L M']
  {F : M →ₛₗ[(σ : L →+* L)] M} {F' : M' →ₛₗ[(σ : L →+* L)] M'}

/-- Let `U` be an open of `Z` whose preimage is the union of the translates of a wandering open `V`.
Then equivariant maps over `U` extend from a direct summand `M'` of `M` to `M`. On the translate
`φ⁻ᵏ V` the extension of `g` is `g ∘ F'ᵏ ∘ r ∘ F⁻ᵏ`, where `r` is a retraction. -/
private theorem exists_equivariantHomSheafMap_app_eq (hF : Function.Bijective F)
    (hF' : Function.Bijective F') (he : ⇑φ.hom.base = e) {V : Opens X} (hV : IsWanderingOpen e V)
    {U : Opens Z} (hU : ((Opens.map q.hom.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V)
    (f : M' →ₗ[L] M) (hf : ∀ m, f (F' m) = F (f m)) (r : M →ₗ[L] M') (hr : r.comp f = .id)
    (g : (quotientEquivariantHomSheaf w c F').val.obj (op U)) :
    ∃ s, (equivariantHomSheafMap.{v} isTerminalTop c (sheafMap q) (pushforwardSheafEnd w)
      (sheafMap_comp_pushforwardSheafEnd w) f hf).val.app (op U) s = g := by
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.of_ringEquiv σ.symm
  obtain ⟨ρ, -, hρF, hρf⟩ := LinearMap.exists_zpow_conj_of_comp_eq_id hF hF' hf hr
  -- the forgetful functor to types sends a ring homomorphism to its underlying function
  let H := CategoryTheory.forget CommRingCat.{v}
  have hX : TopCat.Presheaf.IsSheaf (X.presheaf ⋙ H) :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' _ _).mp X.IsSheaf
  have hglue (h : ℤ → (pushforwardSheaf q).obj.obj (op U)) :
      ∃! s : (pushforwardSheaf q).obj.obj (op U), ∀ (k : ℤ) ⦃V' : Opens X⦄
        (hV' : V' ≤ (Opens.map q.hom.base).obj U), (V' : Set X) ⊆ ⇑(e ^ k) ⁻¹' V →
          pushforwardSheafRestrict q hV' s = pushforwardSheafRestrict q hV' (h k) := by
    simp only [pushforwardSheafRestrict_apply]
    exact PresheafedSpace.existsUnique_map_eq_of_isWanderingOpen H hX hV hU h
  choose s hs using fun m ↦ (hglue fun k ↦ equivariantHomSheaf.coe.{v} g (ρ k m)).exists
  let S : M →ₛₗ[coefficientHom isTerminalTop c (op U)] (pushforwardSheaf q).obj.obj (op U) :=
    { toFun := s
      map_add' m m' := (hglue _).unique (hs _) fun k V' hV' hk ↦ by
        simp only [map_add, hs m k hV' hk, hs m' k hV' hk]
      map_smul' a m := (hglue _).unique (hs _) fun k V' hV' hk ↦ by
        simp only [smul_eq_mul, map_mul, map_smul, map_smulₛₗ, hs m k hV' hk] }
  have hS (m : M) : (pushforwardSheafEnd w).hom.app (op U) (S m) = S (F m) := by
    rw [pushforwardSheafEnd_hom_app]
    simp only [pushforwardSheafRestrict_apply] at hs
    refine PresheafedSpace.appLE_eq_of_forall_map_eq H hX he hU _ (hs m) (hs (F m)) fun k ↦ ?_
    rw [hρF]
    exact (congr($(pushforwardSheafEnd_hom_app w _) _)).symm.trans
      (equivariantHomSheaf.app_coe_apply.{v} g (ρ k m))
  refine ⟨equivariantHomSheaf.mk.{v} S hS, equivariantHomSheaf.ext.{v} <|
    (coe_equivariantHomSheafMap_app.{v} f hf _).trans <| LinearMap.ext fun m ↦ ?_⟩
  rw [equivariantHomSheaf.coe_mk.{v}]
  refine (hglue fun _ ↦ equivariantHomSheaf.coe.{v} g m).unique (fun k V' hV' hk ↦ ?_)
    fun _ _ _ _ ↦ rfl
  exact (hs (f m) k hV' hk).trans congr(pushforwardSheafRestrict q hV'
    (equivariantHomSheaf.coe.{v} g ($(hρf k) m)))

/-- **Equivariant maps extend locally from a direct summand.** Let `f : M' → M` be a linear map that
intertwines `F'` and `F` and has an `L`-linear retraction, which need not intertwine them. If `F`
and `F'` are bijective, `φ` is a homeomorphism on points, `q` is the quotient by `φ` on points, and
every point of `X` lies in a wandering open, then restriction of equivariant maps along `f` is an
epimorphism of sheaves of modules. -/
theorem epi_equivariantHomSheafMap [IsIso φ.hom.base]
    (hq : IsColimit (Cofork.ofπ (f := 𝟙 _) (g := φ.hom.base) q.hom.base
      (congrArg PresheafedSpace.Hom.base w)))
    (hF : Function.Bijective F) (hF' : Function.Bijective F')
    (hφ : nonwanderingSet φ.hom.base = ∅) (f : M' →ₗ[L] M) (hf : ∀ m, f (F' m) = F (f m))
    (r : M →ₗ[L] M') (hr : r.comp f = .id) :
    Epi (equivariantHomSheafMap.{v} isTerminalTop c (sheafMap q) (pushforwardSheafEnd w)
      (sheafMap_comp_pushforwardSheafEnd w) f hf) := by
  -- the homeomorphism underlying `φ`, whose underlying function is `φ.hom.base` by definition
  let e : X ≃ₜ X := TopCat.homeoOfIso (asIso φ.hom.base)
  have he : ⇑φ.hom.base = e := rfl
  refine (_root_.SheafOfModules.epi_iff_isLocallySurjective _).mpr ⟨fun {W} g z hz ↦ ?_⟩
  obtain ⟨V, U, hV, hzU, hUW, -, hU⟩ :=
    TopCat.exists_isWanderingOpen_of_isColimit_cyclicQuotient hq he hφ hz
  -- the maps on sections of the presheaves of abelian groups are those of the sheaves of modules,
  -- by definition
  exact ⟨U, homOfLE hUW, exists_equivariantHomSheafMap_app_eq hF hF' he hV hU f hf r hr
    ((quotientEquivariantHomSheaf w c F').val.map (homOfLE hUW).op g), hzU⟩

end Epi

end SheafOfModules

end

end TauCeti
