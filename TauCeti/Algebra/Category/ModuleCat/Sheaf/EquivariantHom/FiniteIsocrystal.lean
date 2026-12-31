/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.EquivariantHom.CyclicQuotient

import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExactImageSieve
import TauCeti.CategoryTheory.Sites.LocallyBijective
import TauCeti.LinearAlgebra.Basis.Semilinear.Dual

/-!
# The sheaf of modules attached to a finite isocrystal

Let `B` be a sheaf of commutative rings on a site with an endomorphism `φ`, let `ι : A ⟶ B` be a
morphism with `ι ≫ φ = ι`, and let `c : L →+* B(T)` be a ring homomorphism from a field with an
automorphism `σ` to the global sections of `B`. To a finite isocrystal `D` over `(L, σ)`, with
Frobenius `Φ`, we attach the sheaf of `A`-modules of equivariant maps
(`TauCeti.SheafOfModules.equivariantHomSheaf`) out of the dual isocrystal: its sections over `U` are
the `L`-linear maps `g : D^∨ → B(U)` with `φ ∘ g = g ∘ Φ^∨`.

This is defined for every `c`. Suppose now that `φ ∘ c = c ∘ σ`, so that `φ ⊗ Φ` is a well-defined
endomorphism of `B(U) ⊗[L] D`. An `L`-linear map `D^∨ → B(U)` is the same as an element of
`B(U) ⊗[L] D`, and it is equivariant exactly when this element is fixed by `φ ⊗ Φ`. In the
coordinates of a basis `b` of `D` with `Φ b_j = ∑ i, a i j • b_i`, the sections are then the
families `s` with

```text
s i = ∑ j, a i j * φ (s j).
```

The construction is a functor `TauCeti.SheafOfModules.isocrystalSheaf` on finite isocrystals. It
is additive and left exact. Let now `φ` be an endomorphism of a ringed space `X` that is a
homeomorphism on points, for instance an automorphism. Suppose that every point of `X` lies in a
wandering open, and let `A` be the structure sheaf of the quotient `Z = X / φ^ℤ`. Then the functor
is exact. If moreover `φ ∘ c = c ∘ σ`, then its values are finite locally free, with local bases
given by the bases of `D`.

## Main definitions

* `TauCeti.SheafOfModules.isocrystalSheaf`: the functor from finite isocrystals to sheaves of
  `A`-modules.
* `TauCeti.SheafOfModules.quotientIsocrystalSheaf`: the functor for the quotient of a ringed space.
* `TauCeti.SheafOfModules.isocrystalSheafCoordinates`: the `A(U)`-submodule of the families `s`
  with `s i = ∑ j, a i j * φ (s j)`.
* `TauCeti.SheafOfModules.isocrystalSheafSectionsEquiv`: the `A(U)`-linear equivalence that
  describes the sections in the coordinates of a basis, if `φ ∘ c = c ∘ σ`.

## Main results

* `TauCeti.SheafOfModules.preservesFiniteLimits_isocrystalSheaf`: the functor is left exact.
* `TauCeti.SheafOfModules.exists_isLocalBasis_quotientIsocrystalSheaf`,
  `TauCeti.SheafOfModules.isFiniteLocallyFree_quotientIsocrystalSheaf`: over the quotient of a
  ringed space its values are finite locally free, of the rank of the isocrystal, if
  `φ ∘ c = c ∘ σ`.
* `TauCeti.SheafOfModules.preservesFiniteColimits_quotientIsocrystalSheaf`,
  `TauCeti.SheafOfModules.shortExact_map_quotientIsocrystalSheaf`: over the quotient of a ringed
  space the functor is exact.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §II.2, where this functor is used for the
  Fargues–Fontaine curve.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.SheafedSpace CategoryTheory CategoryTheory.Limits Opposite
  TopologicalSpace Topology

namespace TauCeti

universe u v₁ u₁

noncomputable section

namespace SheafOfModules

variable {E : Type*} [CommRing E] {L : Type u} [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}

/-! ### The functor -/

section Site

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] {A B : Sheaf J CommRingCat.{u}}
  {T : C} (hT : IsTerminal T) (c : L →+* B.obj.obj (op T)) (ι : A ⟶ B) (φ : B ⟶ B) (hφ : ι ≫ φ = ι)

variable (σ) in
/-- **The sheaf of modules attached to a finite isocrystal**, as a functor. The sections over `U` of
the sheaf attached to `D` are the `L`-linear maps `g : D^∨ → B(U)` with `φ ∘ g = g ∘ Φ^∨`. If
`φ ∘ c = c ∘ σ`, these are the vectors of `B(U) ⊗[L] D` fixed by `φ ⊗ Φ`. A morphism `f : D ⟶ D'`
acts by composition with the transpose `D'^∨ → D^∨`. -/
-- Exposed so that the sections of the values are those of `equivariantHomSheaf`, by definition:
-- statements about them are in terms of `equivariantHomSheaf.coe`.
@[expose, simps]
def isocrystalSheaf : FiniteIsocrystal.{u} σ ⥤ _root_.SheafOfModules.{u} (ringCatSheaf A) where
  obj D := equivariantHomSheaf hT c ι φ hφ D.dualFrobenius
  map f := equivariantHomSheafMap hT c ι φ hφ f.hom.dualMap f.dualMap_dualFrobenius
  map_id D := by
    simp only [FiniteIsocrystal.hom_id, LinearMap.dualMap_id, equivariantHomSheafMap_id]
  map_comp f g := by
    simp only [FiniteIsocrystal.hom_comp, ← LinearMap.dualMap_comp_dualMap]
    rw [← equivariantHomSheafMap_comp]

instance : (isocrystalSheaf σ hT c ι φ hφ).Additive where
  map_add {D D' f g} := by
    have h : (f + g).hom.dualMap = f.hom.dualMap + g.hom.dualMap := by ext; simp
    simp only [isocrystalSheaf_map, h]
    exact equivariantHomSheafMap_add _ _ f.dualMap_dualFrobenius g.dualMap_dualFrobenius

section Sections

variable {hT c ι φ hφ} {D : FiniteIsocrystal.{u} σ} {U : Cᵒᵖ} {I : Type*} [Fintype I]
  (b : Module.Basis I L D)

/-- In the coordinates `s i` of a basis `b` on which the Frobenius has the matrix `a i j`, an
equivariant map satisfies `s i = ∑ j, a i j * φ (s j)`. -/
theorem coe_equivariantHomSheaf_coord
    (g : (equivariantHomSheaf hT c ι φ hφ D.dualFrobenius).val.obj U) (i : I) :
    equivariantHomSheaf.coe g (b.coord i) =
      ∑ j, B.coefficientHom hT c U (b.repr (D.frobenius (b j)) i) *
        φ.hom.app U (equivariantHomSheaf.coe g (b.coord j)) := by
  have h : b.coord i = ∑ j, b.repr (D.frobenius (b j)) i • D.dualFrobenius (b.coord j) :=
    LinearMap.ext fun x ↦ by
      conv_lhs => rw [← D.sum_dualFrobenius_coord_smul_frobenius b x]
      simp [mul_comm]
  conv_lhs => rw [h]
  simp

variable (hT c U) in
/-- The families `s : I → B(U)` with `s i = ∑ j, a i j * φ (s j)`, where `a i j` is the matrix of
the Frobenius of the isocrystal `D` in the basis `b`, as an `A(U)`-submodule of `I → B(U)`. Here
`A(U)` acts on `B(U)` through `ι`. -/
def isocrystalSheafCoordinates (hφ : ι ≫ φ = ι) :
    letI := (ι.hom.app U).hom.toAlgebra
    Submodule (A.obj.obj U) (I → B.obj.obj U) :=
  letI := (ι.hom.app U).hom.toAlgebra
  { carrier := {s | ∀ i, s i =
      ∑ j, B.coefficientHom hT c U (b.repr (D.frobenius (b j)) i) * φ.hom.app U (s j)}
    add_mem' {s t} hs ht i := by
      simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, ← hs i, ← ht i]
    zero_mem' i := by simp
    smul_mem' r s hs i := by
      have hr : φ.hom.app U (ι.hom.app U r) = ι.hom.app U r :=
        isEigensection_one_iff.mp (isEigensection_app (hT := hT) hφ r)
      simp only [Pi.smul_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, hr]
      conv_lhs => rw [hs i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _ }

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] in
@[simp]
theorem mem_isocrystalSheafCoordinates {s : I → B.obj.obj U} :
    s ∈ isocrystalSheafCoordinates hT c U b hφ ↔ ∀ i, s i =
      ∑ j, B.coefficientHom hT c U (b.repr (D.frobenius (b j)) i) * φ.hom.app U (s j) :=
  .rfl

variable (hT ι hφ) in
/-- **The sections in coordinates.** Let `b` be a basis of the isocrystal `D`, with Frobenius matrix
`a i j = b.repr (Φ (b j)) i`, and suppose that `φ` acts on the coefficients through `σ`. The
sections over `U` of the sheaf attached to `D` are the families `s : I → B(U)` with
`s i = ∑ j, a i j * φ (s j)`, the coordinates of the vectors of `B(U) ⊗[L] D` fixed by `φ ⊗ Φ`. -/
def isocrystalSheafSectionsEquiv (hc : ∀ a, φ.hom.app (op T) (c a) = c (σ a)) :
    letI := (ι.hom.app U).hom.toAlgebra
    (equivariantHomSheaf hT c ι φ hφ D.dualFrobenius).val.obj U ≃ₗ[A.obj.obj U]
      isocrystalSheafCoordinates hT c U b hφ :=
  letI := (ι.hom.app U).hom.toAlgebra
  letI := Classical.decEq I
  { toFun g := ⟨fun i ↦ equivariantHomSheaf.coe g (b.coord i),
      mem_isocrystalSheafCoordinates b |>.mpr (coe_equivariantHomSheaf_coord b g)⟩
    map_add' g g' := Subtype.ext <| funext fun i ↦ by simp
    map_smul' r g := Subtype.ext <| funext fun i ↦ by
      simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    invFun s := equivariantHomSheaf.mk
        ((b.dualBasis.semilinearMapEquivFun (B.obj.obj U) (B.coefficientHom hT c U)).symm s.val)
        fun ℓ ↦ by
      have h (j : I) : σ (ℓ (b j)) =
          ∑ i, D.dualFrobenius ℓ (b i) * b.repr (D.frobenius (b j)) i := by
        rw [← D.dualFrobenius_apply_frobenius]
        conv_lhs => rw [← b.sum_repr (D.frobenius (b j))]
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      have hs := (mem_isocrystalSheafCoordinates b).mp s.property
      simp only [Module.Basis.dualBasis_semilinearMapEquivFun_symm_apply, smul_eq_mul, map_sum,
        map_mul, Sheaf.app_coefficientHom hT hc, h, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [hs i, Finset.mul_sum]
      simp [mul_assoc]
    left_inv g := by
      refine equivariantHomSheaf.ext ((equivariantHomSheaf.coe_mk _ _).trans ?_)
      refine (LinearEquiv.symm_apply_eq _).mpr (funext fun i ↦ ?_)
      rw [Module.Basis.semilinearMapEquivFun_apply, Module.Basis.coe_dualBasis]
    right_inv s := by
      ext i
      simp only [equivariantHomSheaf.coe_mk, ← Module.Basis.coe_dualBasis,
        Module.Basis.semilinearMapEquivFun_symm_apply_basis] }

@[simp]
theorem isocrystalSheafSectionsEquiv_apply_coe (hc : ∀ a, φ.hom.app (op T) (c a) = c (σ a))
    (g : (equivariantHomSheaf hT c ι φ hφ D.dualFrobenius).val.obj U) (i : I) :
    (isocrystalSheafSectionsEquiv hT ι hφ b hc g).val i = equivariantHomSheaf.coe g (b.coord i) :=
  (rfl)

/-- The equivariant map with coordinates `s i` is `ℓ ↦ ∑ i, ℓ (b i) * s i`. -/
@[simp]
theorem coe_isocrystalSheafSectionsEquiv_symm_apply
    (hc : ∀ a, φ.hom.app (op T) (c a) = c (σ a))
    (s : isocrystalSheafCoordinates hT c U b hφ) (ℓ : Module.Dual L D) :
    equivariantHomSheaf.coe ((isocrystalSheafSectionsEquiv hT ι hφ b hc).symm s) ℓ =
      ∑ i, B.coefficientHom hT c U (ℓ (b i)) * s.val i := by
  obtain ⟨g, rfl⟩ := (isocrystalSheafSectionsEquiv hT ι hφ b hc).surjective s
  rw [LinearEquiv.symm_apply_apply]
  conv_lhs => rw [← b.sum_dual_apply_smul_coord ℓ]
  simp only [map_sum, map_smulₛₗ, smul_eq_mul, isocrystalSheafSectionsEquiv_apply_coe]

end Sections

/-! ### Left exactness -/

section LeftExact

variable {hT c ι φ hφ}

/-- **The functor from isocrystals to sheaves of modules is left exact.** -/
instance preservesFiniteLimits_isocrystalSheaf [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    PreservesFiniteLimits (isocrystalSheaf σ hT c ι φ hφ) := by
  have := hasSheafify_of_hasWeakSheafify J AddCommGrpCat.{u}
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr fun S hS ↦ ?_
  obtain ⟨-, hex, hsurj⟩ := hS.finiteIsocrystal_shortExact_dualMap
  refine ⟨(ShortComplex.sheafOfModules_exact_iff_imageSieve_mem _).mpr fun U x hx ↦ ?_,
    mono_equivariantHomSheafMap _ _ hsurj⟩
  -- An equivariant map `x` out of `D₂^∨` with zero restriction to `D₃^∨` factors through `D₁^∨`. By
  -- definition the sections of the terms of the mapped complex are equivariant maps, and its
  -- morphisms are given by `equivariantHomSheafMap`, also as maps of presheaves of abelian groups.
  let x' : (equivariantHomSheaf hT c ι φ hφ S.X₂.dualFrobenius).val.obj (op U) := x
  have hx' (ℓ : Module.Dual L S.X₃) : equivariantHomSheaf.coe x' (S.g.hom.dualMap ℓ) = 0 := by
    have h : (equivariantHomSheafMap hT c ι φ hφ _ S.g.dualMap_dualFrobenius).val.app (op U) x' =
      0 := hx
    exact congr($((coe_equivariantHomSheafMap_app _ _ x').symm.trans
      ((congrArg _ h).trans equivariantHomSheaf.coe_zero)) ℓ)
  obtain ⟨r, hr⟩ := S.f.hom.dualMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  have hxr (ℓ : Module.Dual L S.X₂) : equivariantHomSheaf.coe x' (r (S.f.hom.dualMap ℓ)) =
      equivariantHomSheaf.coe x' ℓ := by
    obtain ⟨ℓ', hℓ'⟩ := (hex (r (S.f.hom.dualMap ℓ) - ℓ)).mp (by
      rw [map_sub, sub_eq_zero]
      exact congr($hr _))
    rw [← sub_eq_zero, ← map_sub, ← hℓ', hx']
  let y : (equivariantHomSheaf hT c ι φ hφ S.X₁.dualFrobenius).val.obj (op U) :=
    equivariantHomSheaf.mk ((equivariantHomSheaf.coe x').comp r) fun ℓ ↦ by
      obtain ⟨ℓ, rfl⟩ := hsurj ℓ
      rw [← FiniteIsocrystal.Hom.dualMap_dualFrobenius, LinearMap.comp_apply, LinearMap.comp_apply,
        hxr, hxr, equivariantHomSheaf.app_coe_apply]
  have hy : (equivariantHomSheafMap hT c ι φ hφ _ S.f.dualMap_dualFrobenius).val.app (op U) y =
      x' := equivariantHomSheaf.ext <| (coe_equivariantHomSheafMap_app _ _ y).trans <|
    LinearMap.ext fun ℓ ↦ by
      rw [equivariantHomSheaf.coe_mk, LinearMap.comp_apply, LinearMap.comp_apply, hxr]
  let G := isocrystalSheaf σ hT c ι φ hφ
  exact J.superset_covering (fun V f _ ↦ ⟨(G.obj S.X₁).val.map f.op y,
    (PresheafOfModules.naturality_apply _ f.op y).trans congr((G.obj S.X₂).val.map f.op $hy)⟩)
      (J.top_mem U)

end LeftExact

end Site

/-! ### The quotient of a ringed space by an automorphism -/

section CyclicQuotient

variable {X Z : SheafedSpace.{_, _, u} CommRingCat.{u}} {φ : X ⟶ X} {q : X ⟶ Z}
  {w : 𝟙 X.toPresheafedSpace ≫ q.hom = φ.hom ≫ q.hom}

variable (σ w) in
/-- The functor from finite isocrystals to sheaves of `𝒪_Z`-modules, for the endomorphism of
`q_* 𝒪_X` given by an endomorphism `φ` of `X` over `Z`. -/
abbrev quotientIsocrystalSheaf (c : L →+* (pushforwardSheaf q).obj.obj (op ⊤)) :
    FiniteIsocrystal.{u} σ ⥤ _root_.SheafOfModules.{u} (ringCatSheaf Z.sheaf) :=
  isocrystalSheaf.{u} σ isTerminalTop c (sheafMap q) (pushforwardSheafEnd w)
    (sheafMap_comp_pushforwardSheafEnd w)

section LocallyFree

variable (hq : IsColimit (Cofork.ofπ q.hom w))
  {c : L →+* (pushforwardSheaf q).obj.obj (op ⊤)}
  (hc : ∀ a, (pushforwardSheafEnd w).hom.app (op ⊤) (c a) = c (σ a))
include hq hc

/-- **Local bases of the sheaf attached to an isocrystal.** Let `U` be the image of a wandering
open `V` of `X` in the quotient `Z` of `X` by `φ`, where `φ` is a homeomorphism on points. If `φ`
acts on the coefficients through `σ`, then a basis `b` of the isocrystal `D` gives a local basis
over `U` of the sheaf attached to `D`: its members restrict on `V` to the evaluations at the `b i`,
that is, to the vectors `1 ⊗ b i` of `𝒪_X(V) ⊗[L] D`. -/
theorem exists_isLocalBasis_quotientIsocrystalSheaf (D : FiniteIsocrystal.{u} σ) {e : X ≃ₜ X}
    (he : ⇑φ.hom.base = e) {V : Opens X} (hV : IsWanderingOpen e V) {U : Opens Z}
    (hVU : q.hom.base '' V = U) {I : Type*} [Fintype I] (b : Module.Basis I L D) :
    ∃ s : I → (quotientEquivariantHomSheaf w c D.dualFrobenius).val.obj (op U),
      _root_.SheafOfModules.IsLocalBasis (C := Opens Z) (R := Z.sheaf) _ s ∧ ∀ i ℓ,
        equivariantHomSheafRestrict w c D.dualFrobenius (Set.image_subset_iff.mp hVU.le) (s i) ℓ =
          Sheaf.coefficientHom ⟨X.presheaf, X.IsSheaf⟩ isTerminalTop c (op V) (ℓ (b i)) := by
  classical
  obtain ⟨s, hs, h⟩ := exists_isLocalBasis_quotientEquivariantHomSheaf (σ := σ.toRingEquiv) hq hc
    D.dualFrobenius_bijective he hV hVU b.dualBasis
  exact ⟨s, hs, fun i ℓ ↦ (h i ℓ).trans <| congrArg _ (b.dualBasis_repr ℓ i)⟩

/-- **The sheaf of modules attached to an isocrystal is a vector bundle** on the quotient by `φ`, if
`φ` is a homeomorphism on points for which every point lies in a wandering open, and acts on the
coefficients through `σ`. -/
theorem isFiniteLocallyFree_quotientIsocrystalSheaf [IsIso φ.hom.base]
    (hφ : nonwanderingSet φ.hom.base = ∅)
    (D : FiniteIsocrystal.{u} σ) :
    _root_.SheafOfModules.isFiniteLocallyFree (ringCatSheaf Z.sheaf)
      ((quotientIsocrystalSheaf σ w c).obj D) :=
  isFiniteLocallyFree_quotientEquivariantHomSheaf (σ := σ.toRingEquiv) hq hc
    D.dualFrobenius_bijective hφ

end LocallyFree

/-! ### Exactness over the quotient -/

section Exact

variable [IsIso φ.hom.base] (hq : IsColimit (Cofork.ofπ (f := 𝟙 _) (g := φ.hom.base) q.hom.base
    (congrArg PresheafedSpace.Hom.base w)))
  (hφ : nonwanderingSet φ.hom.base = ∅) {c : L →+* (pushforwardSheaf q).obj.obj (op ⊤)}
include hq hφ

/-- The functor `quotientIsocrystalSheaf` preserves epimorphisms. -/
private theorem epi_map_quotientIsocrystalSheaf {D D' : FiniteIsocrystal.{u} σ} (f : D ⟶ D')
    [Epi f] : Epi ((quotientIsocrystalSheaf σ w c).map f) := by
  obtain ⟨r, hr⟩ := f.hom.dualMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr <|
    LinearMap.dualMap_injective_of_surjective ((FiniteIsocrystal.epi_iff_surjective f).mp ‹_›))
  exact epi_equivariantHomSheafMap (σ := σ.toRingEquiv) hq D.dualFrobenius_bijective
    D'.dualFrobenius_bijective hφ _ _ r hr

/-- **The functor from isocrystals to sheaves of modules on the quotient carries short exact
sequences to short exact sequences**, if `φ` is a homeomorphism on points, `q` is the quotient by
`φ` on points, and every point lies in a wandering open. The coefficients can be arbitrary. -/
theorem shortExact_map_quotientIsocrystalSheaf {S : ShortComplex (FiniteIsocrystal.{u} σ)}
    (hS : S.ShortExact) : (S.map (quotientIsocrystalSheaf σ w c)).ShortExact := by
  obtain ⟨hex, hmono⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mp
    (inferInstance : PreservesFiniteLimits (quotientIsocrystalSheaf σ w c)) S hS
  have := hS.epi_g
  exact { exact := hex, mono_f := hmono, epi_g := epi_map_quotientIsocrystalSheaf hq hφ S.g }

/-- **The functor from isocrystals to sheaves of modules on the quotient is right exact**, under the
hypotheses of `shortExact_map_quotientIsocrystalSheaf`. With
`preservesFiniteLimits_isocrystalSheaf`, it is exact. -/
theorem preservesFiniteColimits_quotientIsocrystalSheaf :
    PreservesFiniteColimits (quotientIsocrystalSheaf σ w c) :=
  (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr fun _ hS ↦
    have h := shortExact_map_quotientIsocrystalSheaf hq hφ hS
    ⟨h.exact, h.epi_g⟩

end Exact

end CyclicQuotient

end SheafOfModules

end

end TauCeti
