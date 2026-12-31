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

import TauCeti.Topology.Category.TopCat.CyclicQuotient

/-!
# Equivariant maps on the quotient of a ringed space by an automorphism

Let `φ` be an automorphism of a ringed space `X` and let `q : X ⟶ Z` be the quotient by `φ`, a
coequalizer of `𝟙 X` and `φ`. Let `c : L →+* 𝒪_X(X)` be a ring homomorphism and `σ` an automorphism
of `L` with `φ ∘ c = c ∘ σ`. An `L`-module `M` with a bijective `σ`-semilinear endomorphism `F`
defines the sheaf of `𝒪_Z`-modules of equivariant maps
(`TauCeti.SheafOfModules.equivariantHomSheaf`), whose sections over `U` are the `L`-linear maps
`g : M → 𝒪_X(q⁻¹ U)` with `φ (g m) = g (F m)`.

Over the image `U` of a wandering open `V` of `X`, an equivariant map is determined by its
restriction to `V`, which can be an arbitrary `L`-linear map `M → 𝒪_X(V)`. Hence, if every point of
`X` lies in a wandering open,

* a finite basis of `M` gives local bases of the sheaf of equivariant maps, so this sheaf is finite
  locally free, of the rank of `M`, if `M` is finite free;
* restriction along the inclusion of a direct summand `M' → M` with `F M' = M'` is an epimorphism of
  sheaves, although the complement need not be stable under `F`.

For `M` finite free this is descent along `q` of finite free modules with a semilinear Frobenius.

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
* `TauCeti.SheafOfModules.isFiniteLocallyFree_quotientEquivariantHomSheaf`: if `M` is finite free
  and every point of `X` lies in a wandering open, then the sheaf of equivariant maps is finite
  locally free.
* `TauCeti.SheafOfModules.epi_equivariantHomSheafMap`: if every point of `X` lies in a wandering
  open, then the morphism induced by an injection with a linear retraction is an epimorphism.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §II.2, where vector bundles on the
  Fargues–Fontaine curve are obtained from isocrystals in this way.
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

/-- The ring homomorphism from `L` to the functions on an open `V` of `X` given by a ring
homomorphism `c` from `L` to the global functions on `X`. -/
def coefficientHomRestrict (V : Opens X) : L →+* X.presheaf.obj (op V) :=
  (pushforwardSheafRestrict q (U := ⊤) (V := V) le_top).comp c

/-- The coefficients over `V` are the restrictions of the global functions `c a`. -/
theorem coefficientHomRestrict_apply (V : Opens X) (a : L) :
    coefficientHomRestrict c V a = pushforwardSheafRestrict q le_top (c a) :=
  (rfl)

/-- The coefficients over an open `U` of `Z` restrict to the coefficients over `V ⊆ q⁻¹ U`. -/
@[simp]
theorem pushforwardSheafRestrict_coefficientHom (hVU : V ≤ (Opens.map q.hom.base).obj U) (a : L) :
    pushforwardSheafRestrict q hVU (coefficientHom isTerminalTop c (op U) a) =
      coefficientHomRestrict c V a := by
  rw [coefficientHom_apply, coefficientHomRestrict, RingHom.comp_apply]
  exact (map_pushforwardSheafRestrict le_top hVU (isTerminalTop.from U) (𝟙 V) (c a)).symm.trans
    congr($(X.presheaf.map_id _) _)

@[simp]
theorem map_coefficientHomRestrict {V' : Opens X} (j : V' ⟶ V) (a : L) :
    X.presheaf.map j.op (coefficientHomRestrict c V a) = coefficientHomRestrict c V' a :=
  (map_pushforwardSheafRestrict le_top le_top (𝟙 ⊤) j (c a)).trans
    congr(pushforwardSheafRestrict q le_top ($((pushforwardSheaf q).obj.map_id _) (c a)))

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
      →ₛₗ[(q.hom.appLE U V hVU).hom] M →ₛₗ[coefficientHomRestrict c V] X.presheaf.obj (op V) where
  toFun g :=
    { toFun m := pushforwardSheafRestrict q hVU (equivariantHomSheaf.coe.{v} g m)
      map_add' := by simp
      map_smul' a m := by simp }
  map_add' g g' := LinearMap.ext fun m ↦ by simp [equivariantHomSheaf.coe_add.{v}]
  map_smul' r g := LinearMap.ext fun m ↦ by simp [equivariantHomSheaf.coe_smul.{v}]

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

/-- Restriction of a linear combination of equivariant maps. -/
private theorem equivariantHomSheafRestrict_linearCombination
    (hVU : V ≤ (Opens.map q.hom.base).obj U) {I : Type*} [Fintype I]
    (t : I → (quotientEquivariantHomSheaf w c F).val.obj (op U)) (a : I → Z.sheaf.obj.obj (op U))
    (m : M) :
    equivariantHomSheafRestrict w c F hVU (Fintype.linearCombination (Z.sheaf.obj.obj (op U))
      (M := PresheafOfModulesOfCommRing.obj (R := Z.sheaf.obj)
        (quotientEquivariantHomSheaf w c F).val (op U)) t a) m =
      ∑ i, q.hom.appLE U V hVU (a i) * equivariantHomSheafRestrict w c F hVU (t i) m := by
  -- the module of sections over the commutative ring `𝒪_Z(U)` is by definition the module over its
  -- image in `RingCat`
  refine congr(equivariantHomSheafRestrict w c F hVU $(Fintype.linearCombination_apply ..) m).trans
    ((congr($(map_sum (equivariantHomSheafRestrict w c F hVU) _ _) m)).trans ?_)
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    congr($(map_smulₛₗ (equivariantHomSheafRestrict w c F hVU) (a i) (t i)) m)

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
  exact PresheafedSpace.existsUnique_appLE_eq_apply_and_map_eq_of_isWanderingOpen
    X.IsSheaf he hV hU hVU _ G g

/-- **Equivariant maps over the image of a wandering open.** Let `V` be a wandering open of `X` and
`U` an open of `Z` whose preimage in `X` is the union of the translates of `V` by the integer powers
of `φ`, for instance the image of `V` if `q` is the quotient by `φ` on points. If `F` is bijective
and semilinear for an automorphism `σ` of `L` through which `φ` acts on the coefficients, then
restriction to `V` is a bijection from the equivariant maps over `U` to all semilinear maps
`M → 𝒪_X(V)`. -/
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

/-! ### Local bases and local surjectivity -/

section Local

variable (hq : IsColimit (Cofork.ofπ q.hom w)) [IsIso φ] {e : X ≃ₜ X}
  {L : Type w} [Semiring L] {c : L →+* (pushforwardSheaf q).obj.obj (op ⊤)} {σ : L ≃+* L}
  {M : Type v} [AddCommMonoid M] [Module L M] {F : M →ₛₗ[(σ : L →+* L)] M}
include hq

/-- **Local bases of the sheaf of equivariant maps.** Let `U` be the image in the quotient `Z` of a
wandering open `V` of `X`. If `F` is bijective and `φ` acts on the coefficients through `σ`, then a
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
          coefficientHomRestrict c V (b.repr m i) := by
  have hpre {V : Opens X} {U : Opens Z} (h : q.hom.base '' V = U) :
      ((Opens.map q.hom.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V :=
    TopCat.preimage_eq_iUnion_preimage_zpow_of_isColimit_cyclicQuotient
      (isColimitCoforkMapOfIsColimit (PresheafedSpace.forget _) w hq) he
      (Set.image_subset_iff.mp h.le) h.ge
  -- the coordinate functions of `b`
  let g (i : I) : M →ₛₗ[coefficientHomRestrict c V] X.presheaf.obj (op V) :=
    (coefficientHomRestrict c V).toSemilinearMap.comp (b.coord i)
  choose s hs using fun i ↦ (bijective_equivariantHomSheafRestrict hc hF he hV
    (Set.image_subset_iff.mp hVU.le) (hpre hVU)).surjective (g i)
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
  have hρ := bijective_equivariantHomSheafRestrict hc hF he hV' hV'q (hpre hV'W)
  have hθ : Function.Bijective (q.hom.appLE W V' hV'q) :=
    have := PresheafedSpace.isIso_appLE_of_isWanderingOpen hq X.IsSheaf he hV' hV'q hV'W.ge
    (ConcreteCategory.isIso_iff_bijective _).mp this
  -- the restrictions of the `s i` to `W`, and the coordinates of their linear combinations
  let t (i : I) : (quotientEquivariantHomSheaf w c F).val.obj (op W) :=
      (quotientEquivariantHomSheaf w c F).val.map f.op (s i)
  have ht (i : I) (m : M) : equivariantHomSheafRestrict w c F hV'q (t i) m =
      coefficientHomRestrict c V' (b.repr m i) := by
    rw [← map_equivariantHomSheafRestrict (Set.image_subset_iff.mp hVU.le) hV'q f
      (homOfLE inf_le_left), hs]
    exact map_coefficientHomRestrict c _ _
  classical
  have hcoord (a : I → Z.sheaf.obj.obj (op W)) (i : I) :=
    (equivariantHomSheafRestrict_linearCombination hV'q t a (b i)).trans
      (show _ = q.hom.appLE W V' hV'q (a i) by simp [ht, Finsupp.single_apply, apply_ite])
  refine ⟨fun a a' h ↦ funext fun i ↦ hθ.injective ?_, fun g ↦ ?_⟩
  · exact (hcoord a i).symm.trans
      (congr(equivariantHomSheafRestrict w c F hV'q $h (b i)).trans (hcoord a' i))
  · choose a ha using fun i ↦ hθ.surjective (equivariantHomSheafRestrict w c F hV'q g (b i))
    exact ⟨a, hρ.injective (b.ext fun i ↦ (hcoord a i).trans (ha i))⟩

/-- **The sheaf of equivariant maps is finite locally free** if `M` is finite free, `F` is
bijective, `φ` acts on the coefficients through `σ`, and every point of `X` lies in a wandering
open. -/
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

/-- **Equivariant maps extend locally from a direct summand.** Let `f : M' → M` be an injection with
an `L`-linear retraction that intertwines `F'` and `F`; the retraction need not. If `F` and `F'`
are bijective, `φ` acts on the coefficients through `σ`, and every point of `X` lies in a wandering
open, then restriction of equivariant maps along `f` is an epimorphism of sheaves of modules. -/
theorem epi_equivariantHomSheafMap {M' : Type v} [AddCommMonoid M'] [Module L M']
    {F' : M' →ₛₗ[(σ : L →+* L)] M'}
    (hc : ∀ a, (pushforwardSheafEnd w).hom.app (op ⊤) (c a) = c (σ a))
    (hF : Function.Bijective F) (hF' : Function.Bijective F')
    (hφ : nonwanderingSet φ.hom.base = ∅) (f : M' →ₗ[L] M) (hf : ∀ m, f (F' m) = F (f m))
    (r : M →ₗ[L] M') (hr : r.comp f = .id) :
    Epi (equivariantHomSheafMap.{v} isTerminalTop c (sheafMap q) (pushforwardSheafEnd w)
      (sheafMap_comp_pushforwardSheafEnd w) f hf) := by
  -- the homeomorphism underlying `φ`, whose underlying function is `φ.hom.base` by definition
  let e : X ≃ₜ X := TopCat.homeoOfIso (asIso φ.hom.base)
  have he : ⇑φ.hom.base = e := rfl
  refine (_root_.SheafOfModules.epi_iff_isLocallySurjective _).mpr ⟨fun {W} g z hz ↦ ?_⟩
  obtain ⟨V, U, hV, hzU, hUW, hVU, hU⟩ := TopCat.exists_isWanderingOpen_of_isColimit_cyclicQuotient
    (isColimitCoforkMapOfIsColimit (PresheafedSpace.forget _) w hq) he hφ hz
  have hVU := Set.image_subset_iff.mp hVU.le
  -- over `V`, extend by the retraction
  let g' := (quotientEquivariantHomSheaf w c F').val.map (homOfLE hUW).op g
  obtain ⟨s, hs⟩ := (bijective_equivariantHomSheafRestrict hc hF he hV hVU hU).surjective
    ((equivariantHomSheafRestrict w c F' hVU g').comp r)
  have hsg : (equivariantHomSheafMap.{v} isTerminalTop c (sheafMap q) (pushforwardSheafEnd w)
      (sheafMap_comp_pushforwardSheafEnd w) f hf).val.app (op U) s = g' := by
    refine (bijective_equivariantHomSheafRestrict hc hF' he hV hVU hU).injective ?_
    refine (equivariantHomSheafRestrict_equivariantHomSheafMap_app f hf hVU s).trans ?_
    rw [hs, LinearMap.comp_assoc, hr, LinearMap.comp_id]
  -- the maps on sections of the presheaves of abelian groups are those of the sheaves of modules,
  -- by definition
  exact ⟨U, homOfLE hUW, ⟨s, hsg⟩, hzU⟩

end Local

end SheafOfModules

end

end TauCeti
