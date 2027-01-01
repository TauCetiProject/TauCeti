/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.LinearAlgebra.Matrix.BaseChange
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.DirectSum.BaseChange
import TauCeti.Algebra.DirectSum.IsCompl
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
import TauCeti.LinearAlgebra.TensorProduct.Cyclic
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.RingTheory.Flat.Descent
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Change of rings

Restriction of scalars along an isomorphism in `RingCat` is an equivalence of module categories.
The counit of restriction of scalars along a ring equivalence and its inverse act as the
identity on the underlying elements.

It also records three facts about Mathlib's extension of scalars `ModuleCat.extendScalars`.

* Extension of scalars is additive.
* Extension of scalars carries multiplication by a scalar to multiplication by its image
  (`ModuleCat.extendScalars_map_smul`). This transports the curvature equations of a
  matrix factorization when its components are extended along a ring map, so the resulting
  factorization has the image potential.
* Extension of scalars to a localization `T⁻¹R` is localization: for an `R`-module `M`,
  `T⁻¹R ⊗_R M` is isomorphic to the localized module `T⁻¹M` as a `T⁻¹R`-module, by
  `s ⊗ m ↦ s • m / 1` (`ModuleCat.extendScalarsLocalizationIso`). This identifies the
  restriction of the quasi-coherent sheaf `M~` on `Spec R` to a basic open `D(r)` with the sheaf
  associated with `M_r` on `Spec R_r`.

Along the structure map `algebraMap R S` of an `R`-algebra, extension of scalars is the tensor
product `S ⊗[R] M` taken with the algebra module structure of `S`
(`ModuleCat.extendScalarsAlgebraMapIso`), naturally in `M`
(`ModuleCat.extendScalarsAlgebraMapIso_inv_naturality`,
`ModuleCat.extendScalarsAlgebraMapIso_hom_naturality`). In particular the extension of scalars
of a free module `α →₀ R` is the free module `α →₀ S` (`ModuleCat.extendScalarsFinsuppIso`, with
`ModuleCat.extendScalarsFinsuppIso_hom_tmul` and `ModuleCat.extendScalarsFinsuppIso_inv_single`),
naturally for linear maps compatible with the change of coefficients
(`ModuleCat.extendScalarsFinsuppIso_hom_naturality`). Through `extendScalarsAlgebraMapIso`,
extension of scalars along any ring homomorphism preserves finitely generated, finitely presented,
and projective modules (`ModuleCat.finite_extendScalars_obj`,
`ModuleCat.finitePresentation_extendScalars_obj`, `ModuleCat.projective_extendScalars_obj`).
Conversely, a module is finitely generated and projective if its extensions of scalars along a
finite family `R → Sᵢ` with `R → ∏ Sᵢ` faithfully flat are
(`ModuleCat.finite_and_projective_of_extendScalars_of_faithfullyFlat_pi`).
When `S` is flat over `R`, this extension of scalars is exact and so preserves finite limits
(`ModuleCat.preservesFiniteLimits_extendScalars_algebraMap`). For modules in any universe,
extension of scalars along a flat ring homomorphism preserves exact short complexes and homology
(`RingHom.Flat.extendScalars_map_exact`, `RingHom.Flat.preservesHomology_extendScalars`,
`TauCeti.preservesHomology_extendScalars_algebraMap`), so along a flat algebra `S` the homology of
the extension of scalars of a complex `K` is `S ⊗[R]` the homology of `K`
(`HomologicalComplex.homologyTensorIso`), naturally in chain maps
(`HomologicalComplex.homologyTensorIso_hom_naturality`); along a faithfully flat one a short
complex, or a homological complex in a given degree, is exact as soon as its extension of scalars
is (`RingHom.FaithfullyFlat.extendScalars_map_exact_iff`,
`RingHom.FaithfullyFlat.extendScalars_map_exactAt_iff`). For a finite family `R → Sᵢ` with
`R → ∏ Sᵢ` faithfully flat, a short complex is exact as soon as all its extensions of scalars are
(`RingHom.FaithfullyFlat.forall_extendScalars_map_exact_iff`). Along any ring map,
extension of scalars carries flat (faithfully flat) modules to flat (faithfully flat) modules
(`ModuleCat.flat_extendScalars`, `ModuleCat.faithfullyFlat_extendScalars`). An `R`-linear map
`f : M → N` to an `S`-module exhibits `N` as the base change of `M` (`IsBaseChange S f`) exactly
when its adjoint `S ⊗[R] M → N` is bijective; in that case the adjoint morphism of modules is an
isomorphism
(`ModuleCat.isIso_extendRestrictScalarsAdj_homEquiv_symm_of_isBaseChange`).

Restriction of scalars is exact, so it commutes with homology, and on homology classes the
comparison sends the class of a cycle to the class of the same element in the restricted complex
(`HomologicalComplex.homologyMap_restrictScalars_homologyπ`, stated after a further chain map out of
the restricted complex).

Extension of scalars along `f : R →+* S` of the free module `ι →₀ R` is the free module
`ι →₀ S`, by `s ⊗ c ↦ s • f(c)` (`ModuleCat.extendScalarsFinsuppIso`).

The extension of scalars of a module generated by `m₀` is generated by `1 ⊗ m₀`
(`ModuleCat.ExtendScalars.span_singleton_one_tmul_eq_top`), and that of any module is spanned by
the image of the semilinear map `m ↦ 1 ⊗ m` (`ModuleCat.ExtendScalars.oneTmul`,
`ModuleCat.ExtendScalars.span_range_oneTmul`). A basis `(bᵢ)` of `M` gives the basis `1 ⊗ bᵢ` of
its extension of scalars (`ModuleCat.ExtendScalars.basis`, `ModuleCat.ExtendScalars.basis_apply`),
on which extended maps act by the matrix of the original map with entries mapped by `f`
(`ModuleCat.ExtendScalars.map_basis`).
Extension of scalars of a morphism `g` acts by `1 ⊗ m ↦ 1 ⊗ g m`
(`ModuleCat.ExtendScalars.map_oneTmul`), so if `g` has image in `I N` and `f I ⊆ I'`, its
extension has image in `I' (S ⊗_{R,f} N)` (`ModuleCat.ExtendScalars.range_map_le_smul_top`).
For a direct sum decomposition `M = P ⊕ Q`, the extension of scalars is the direct sum of the
spans of `1 ⊗ P` and `1 ⊗ Q`
(`ModuleCat.ExtendScalars.isCompl_span_image_oneTmul`), and a basis `(bᵢ)` of `P` gives the basis
`1 ⊗ bᵢ` of the span of `1 ⊗ P` (`ModuleCat.ExtendScalars.basisSpanImageOneTmul`). The
identifications `R ⊗_R M ≅ M` and `R₃ ⊗_{R₁} M ≅ R₃ ⊗_{R₂} (R₂ ⊗_{R₁} M)` send `1 ⊗ m` to `m` and
to `1 ⊗ (1 ⊗ m)` (`ModuleCat.extendScalarsId_hom_app_oneTmul`,
`ModuleCat.extendScalarsComp_hom_app_oneTmul`).

Morphisms `S ⊗_{R,f} M ⟶ N` out of an extension of scalars are the `f`-semilinear maps
`M → N`, by restriction to `1 ⊗ M` (`ModuleCat.extendScalarsHomEquivSemilinearMap`). The
inverse of Mathlib's adjunction equivalence sends `1 ⊗ m` to `g m`, for `g` from `M` to the
restriction of scalars of `N`
(`ModuleCat.extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul`). The semilinear form
describes a linearization `S ⊗_{S,σ} M ≅ M` of a Frobenius module by its semilinear Frobenius.
The inverse equivalence agrees with the original map on `1 ⊗ m`
(`ModuleCat.extendScalarsHomEquivSemilinearMap_symm_apply_one_tmul`), and commutation of
linearized squares is equivalent to pointwise intertwining
(`ModuleCat.extendScalars_map_comp_extendScalarsHomEquivSemilinearMap_symm_eq_iff`).

For ring homomorphisms `f : R → S`, `f' : R' → S'`, `σ : R → R'` and `σ' : S → S'` with
`σ' ∘ f = f' ∘ σ`, a `σ`-semilinear map `g : M → N` extends to the `σ'`-semilinear map
`S ⊗_{R,f} M → S' ⊗_{R',f'} N`, `s ⊗ m ↦ σ' s ⊗ g m` (`ModuleCat.ExtendScalars.mapSemilinear`),
compatibly with composition and with commuting squares
(`ModuleCat.ExtendScalars.mapSemilinear_comp_mapSemilinear`,
`ModuleCat.ExtendScalars.map_comp_mapSemilinear_of_comm`). This is how a Frobenius on `M` extends
along a homomorphism of rings with Frobenius lifts. For the identity of `M` it gives the change of
coefficients `S ⊗_{R,f} M → T ⊗_{R,g ∘ f} M` along `g : S → T`
(`ModuleCat.ExtendScalars.mapRingHom`).
-/

public section

universe u v w

namespace ModuleCat

open CategoryTheory
open scoped ChangeOfRings

section RestrictScalars

/-- Restriction of scalars along an isomorphism in `RingCat` is an equivalence. -/
instance restrictScalars_isEquivalence_of_isIso {R S : RingCat.{u}} (f : R ⟶ S) [IsIso f] :
    (restrictScalars.{v} f.hom).IsEquivalence :=
  restrictScalars_isEquivalence_of_ringEquiv (asIso f).ringCatIsoToRingEquiv

-- Mathlib's `ModuleCat` and its scalar-restriction equivalence require rings.
variable {R S : Type*} [Ring R] [Ring S]

-- Simplify before Mathlib expands the counit into scalar-restriction comparison maps.
-- The component simp lemmas alone leave their bundled linear-map composite unreduced.
/-- The counit of restriction of scalars along a ring equivalence keeps each element. -/
@[simp↓]
theorem restrictScalarsEquivalenceOfRingEquiv_counitIso_hom_app_apply (e : R ≃+* S)
    (M : ModuleCat.{v} R) (x : M) :
    (restrictScalarsEquivalenceOfRingEquiv e).counitIso.hom.app M x = x := (rfl)

/-- The inverse counit of restriction of scalars along a ring equivalence keeps each element. -/
@[simp↓]
theorem restrictScalarsEquivalenceOfRingEquiv_counitIso_inv_app_apply (e : R ≃+* S)
    (M : ModuleCat.{v} R) (x : M) :
    (restrictScalarsEquivalenceOfRingEquiv e).counitIso.inv.app M x = x := (rfl)

end RestrictScalars

section Additive

variable {S : Type u} {T : Type v} [CommRing S] [CommRing T]

/-- Extension of scalars is additive. -/
instance (f : S →+* T) : (extendScalars f).Additive where
  map_add := by
    intro M N g h
    let _ : Algebra S T := f.toAlgebra
    apply hom_ext
    exact LinearMap.baseChange_add _ _

end Additive

section SMul

/-- Extending scalars transports scalar multiples of morphisms along the ring map. -/
@[simp] theorem extendScalars_map_smul {S : Type u} {T : Type v} [CommRing S] [CommRing T]
    (f : S →+* T) {N P : ModuleCat.{w} S} (r : S) (g : N ⟶ P) :
    (extendScalars f).map (r • g) = f r • (extendScalars f).map g := by
  let _ : Algebra S T := f.toAlgebra
  apply hom_ext
  -- Forget the categorical wrappers to apply the linear base-change formula.
  change (r • g.hom).baseChange T = f r • g.hom.baseChange T
  rw [LinearMap.baseChange_smul]
  -- The algebra induced by f has structure map f, and the two scalar actions agree.
  rfl

/-- A scalar `c` of a field `k` acts on the morphisms of modules over a `k`-algebra `S` as its image
in `S`. -/
theorem algebraMap_smul_hom {k : Type*} [Field k] {S : Type u} [CommRing S] [Algebra k S]
    {N P : ModuleCat.{w} S} (c : k) (g : N ⟶ P) : algebraMap k S c • g = c • g := by
  ext x
  simp only [hom_smul, LinearMap.smul_apply]
  exact IsScalarTower.algebraMap_smul S c (g.hom x)

/-- Extending scalars along a morphism of algebras over a field `k` is compatible with the action of
`k` on morphisms. -/
theorem extendScalars_map_algebra_smul {k : Type*} [Field k] {S : Type u} {T : Type v} [CommRing S]
    [CommRing T] [Algebra k S] [Algebra k T] (f : S →ₐ[k] T) {N P : ModuleCat.{w} S} (c : k)
    (g : N ⟶ P) :
    (extendScalars (f : S →+* T)).map (c • g) = c • (extendScalars (f : S →+* T)).map g := by
  rw [← algebraMap_smul_hom c g, extendScalars_map_smul, RingHom.coe_coe, f.commutes,
    algebraMap_smul_hom]

end SMul

section Localization

variable {R : Type u} [CommRing R] (M : ModuleCat.{v} R) (T : Submonoid R)

/-- Extension of scalars to the localization `T⁻¹R` is localization: `T⁻¹R ⊗_R M` is isomorphic
to the localized module `T⁻¹M`, by `s ⊗ m ↦ s • m / 1`.

This transports `LocalizedModule.equivTensorProduct` across the `Module.compHom` structure
used by `ModuleCat.extendScalars`. -/
noncomputable def extendScalarsLocalizationIso :
    (extendScalars (algebraMap R (Localization T))).obj M ≅
      of (Localization T) (LocalizedModule T M) := by
  let φ := algebraMap R (Localization T)
  let A := Localization T
  let E := (restrictScalars φ).obj (of A A)
  let c : E ≃ₗ[A] A := LinearEquiv.refl A A
  let b := TensorProduct.AlgebraTensorModule.congr c (LinearEquiv.refl R M)
  let e := b.trans (LocalizedModule.equivTensorProduct T M).symm
  exact
    { hom := ofHom e.toLinearMap
      inv := ofHom e.symm.toLinearMap
      hom_inv_id := by
        apply hom_ext
        apply LinearMap.ext
        intro x
        exact e.symm_apply_apply x
      inv_hom_id := by
        apply hom_ext
        apply LinearMap.ext
        intro x
        exact e.apply_symm_apply x }

/-- `extendScalarsLocalizationIso` sends `1 ⊗ m` to `m / 1`. -/
@[simp]
theorem extendScalarsLocalizationIso_hom_one_tmul (m : M) :
    (M.extendScalarsLocalizationIso T).hom
      ((1 : Localization T) ⊗ₜ[R,algebraMap R (Localization T)] m) = LocalizedModule.mk m 1 :=
  by
    -- `ModuleCat.extendScalars` uses `Module.compHom`; the tensor-product equivalence uses
    -- the algebra module structure. The congruence map identifies these presentations.
    change (LocalizedModule.equivTensorProduct T M).symm
      ((TensorProduct.AlgebraTensorModule.congr
        (LinearEquiv.refl (Localization T) (Localization T))
        (LinearEquiv.refl R M)) (1 ⊗ₜ[R] m)) = _
    simp

/-- The inverse of `extendScalarsLocalizationIso` sends `m / 1` to `1 ⊗ m`. -/
@[simp]
theorem extendScalarsLocalizationIso_inv_mk_one (m : M) :
    (M.extendScalarsLocalizationIso T).inv (LocalizedModule.mk m 1) =
      (1 : Localization T) ⊗ₜ[R,algebraMap R (Localization T)] m :=
  by
    let i := M.extendScalarsLocalizationIso T
    -- Name the isomorphism to apply its categorical inverse identity.
    change i.inv (LocalizedModule.mk m 1) = _
    rw [← extendScalarsLocalizationIso_hom_one_tmul]
    -- Evaluation of a `ModuleCat` composite is evaluation of its underlying maps.
    change (i.hom ≫ i.inv)
      ((1 : Localization T) ⊗ₜ[R,algebraMap R (Localization T)] m) = _
    erw [i.hom_inv_id, id_apply]
    rfl

/-- `extendScalarsLocalizationIso` sends a pure tensor to the scalar multiple of `m / 1`. -/
@[simp]
theorem extendScalarsLocalizationIso_hom_tmul (s : Localization T) (m : M) :
    (M.extendScalarsLocalizationIso T).hom
      (s ⊗ₜ[R,algebraMap R (Localization T)] m) =
      s • LocalizedModule.mk m 1 := by
  have ht := (ExtendScalars.smul_tmul
    (algebraMap R (Localization T)) (M := M) s 1 m)
  rw [mul_one] at ht
  -- `erw` identifies the scalar actions through `extendScalars`'s `Module.compHom` presentation.
  exact (congrArg (fun x ↦ (M.extendScalarsLocalizationIso T).hom x) ht.symm).trans
    (by erw [map_smul, extendScalarsLocalizationIso_hom_one_tmul])

/-- The inverse of `extendScalarsLocalizationIso` sends `m / t` to `t⁻¹ ⊗ m`. -/
@[simp]
theorem extendScalarsLocalizationIso_inv_mk (m : M) (t : T) :
    (M.extendScalarsLocalizationIso T).inv (LocalizedModule.mk m t) =
      Localization.mk 1 t ⊗ₜ[R,algebraMap R (Localization T)] m := by
  have h : Localization.mk 1 t • LocalizedModule.mk m 1 = LocalizedModule.mk m t := by
    simpa using LocalizedModule.mk_smul_mk 1 m t 1
  rw [← h, map_smul, extendScalarsLocalizationIso_inv_mk_one]
  exact (ExtendScalars.smul_tmul
    (algebraMap R (Localization T)) (M := M) (Localization.mk 1 t) 1 m).trans
      (by rw [mul_one])

end Localization

section AlgebraMap

open scoped TensorProduct

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Extension of scalars along `algebraMap R S` is the tensor product `S ⊗[R] M` with the algebra
module structure of `S`. `ModuleCat.extendScalars` uses the `Module.compHom` structure of `S`;
the two tensor products are identified by the identity of `S`. -/
noncomputable def extendScalarsAlgebraMapIso (M : ModuleCat.{w} R) :
    (extendScalars (algebraMap R S)).obj M ≅ of S (S ⊗[R] M) :=
  let E := (restrictScalars (algebraMap R S)).obj (of S S)
  let c : E ≃ₗ[S] S := LinearEquiv.refl S S
  let e := TensorProduct.AlgebraTensorModule.congr c (LinearEquiv.refl R M)
  { hom := ofHom e.toLinearMap
    inv := ofHom e.symm.toLinearMap
    hom_inv_id := hom_ext (LinearMap.ext e.symm_apply_apply)
    inv_hom_id := hom_ext (LinearMap.ext e.apply_symm_apply) }

/-- `extendScalarsAlgebraMapIso` sends `s ⊗ m` to `s ⊗ m`. -/
@[simp]
theorem extendScalarsAlgebraMapIso_hom_tmul (M : ModuleCat.{w} R) (s : S) (m : M) :
    (extendScalarsAlgebraMapIso M).hom (s ⊗ₜ[R, algebraMap R S] m) =
      s ⊗ₜ[R] m := by
  unfold extendScalarsAlgebraMapIso
  rfl

/-- The inverse of `extendScalarsAlgebraMapIso` sends `s ⊗ m` to `s ⊗ m`. -/
@[simp]
theorem extendScalarsAlgebraMapIso_inv_tmul (M : ModuleCat.{w} R) (s : S) (m : M) :
    (extendScalarsAlgebraMapIso M).inv (s ⊗ₜ[R] m) =
      s ⊗ₜ[R, algebraMap R S] m := by
  unfold extendScalarsAlgebraMapIso
  rfl

/-- `extendScalarsAlgebraMapIso` is natural in the module: it identifies the base change
`S ⊗[R] g` of an `R`-linear map `g` with the extension of scalars of `g`. -/
@[reassoc]
theorem extendScalarsAlgebraMapIso_inv_naturality {M N : ModuleCat.{w} R} (g : M ⟶ N) :
    ofHom (g.hom.baseChange S) ≫ (extendScalarsAlgebraMapIso N).inv =
      (extendScalarsAlgebraMapIso M).inv ≫ (extendScalars (algebraMap R S)).map g := by
  refine hom_ext (LinearMap.ext fun t ↦ ?_)
  induction t using TensorProduct.inductionOn with
  | tmul s x =>
    simp only [hom_comp, LinearMap.comp_apply, hom_ofHom, LinearMap.baseChange_tmul]
    -- `simp` leaves the two inverse comparisons unreduced, so they are rewritten explicitly.
    rw [extendScalarsAlgebraMapIso_inv_tmul, extendScalarsAlgebraMapIso_inv_tmul]
    exact (ExtendScalars.map_tmul (algebraMap R S) g s x).symm
  | add x y hx hy => simp_all

/-- Naturality of the scalar extension identification, evaluated on a pure tensor. -/
theorem extendScalars_map_extendScalarsAlgebraMapIso_inv_tmul {M N : ModuleCat.{w} R}
    (g : M ⟶ N) (s : S) (z : M) :
    (extendScalars (algebraMap R S)).map g ((extendScalarsAlgebraMapIso M).inv (s ⊗ₜ[R] z)) =
      (extendScalarsAlgebraMapIso N).inv (s ⊗ₜ[R] g z) := by
  rw [← ModuleCat.comp_apply, ← extendScalarsAlgebraMapIso_inv_naturality,
    ModuleCat.comp_apply, ModuleCat.ofHom_apply, LinearMap.baseChange_tmul]

/-- `extendScalarsAlgebraMapIso` is natural: it carries the extension of scalars of an `R`-linear
map `φ` to its base change `S ⊗[R] φ`. -/
@[reassoc]
theorem extendScalarsAlgebraMapIso_hom_naturality {M N : ModuleCat.{w} R} (φ : M ⟶ N) :
    (extendScalars (algebraMap R S)).map φ ≫ (extendScalarsAlgebraMapIso N).hom =
      (extendScalarsAlgebraMapIso M).hom ≫ ofHom (φ.hom.baseChange S) := by
  rw [← Iso.inv_comp_eq, ← extendScalarsAlgebraMapIso_inv_naturality_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Naturality of the scalar extension identification, evaluated on an element: the base change of
`φ` corresponds to the extension of scalars of `φ`. -/
theorem baseChange_extendScalarsAlgebraMapIso_hom_apply {M N : ModuleCat.{w} R} (φ : M ⟶ N)
    (z : (extendScalars (algebraMap R S)).obj M) :
    φ.hom.baseChange S ((extendScalarsAlgebraMapIso M).hom z) =
      (extendScalarsAlgebraMapIso N).hom ((extendScalars (algebraMap R S)).map φ z) :=
  (ConcreteCategory.congr_hom (extendScalarsAlgebraMapIso_hom_naturality φ) z).symm

end AlgebraMap

/-- Morphisms between extensions of scalars along a surjective ring map lift if the
source is projective. -/
theorem exists_extendScalars_map_eq {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    {N P : ModuleCat.{w} R} [Module.Projective R N]
    (g : (extendScalars f).obj N ⟶ (extendScalars f).obj P) :
    ∃ g' : N ⟶ P, (extendScalars f).map g' = g := by
  let _ : Algebra R S := f.toAlgebra
  let eN := ModuleCat.extendScalarsAlgebraMapIso (S := S) N
  let eP := ModuleCat.extendScalarsAlgebraMapIso (S := S) P
  let bN := TauCeti.BalancedExtension.tensorProductEquiv R S N
  let bP := TauCeti.BalancedExtension.tensorProductEquiv R S P
  let u := eN.inv ≫ g ≫ eP.hom
  -- Under f.toAlgebra the structure map algebraMap R S is definitionally f.
  obtain ⟨l, hl⟩ := TauCeti.BalancedExtension.exists_map_eq_of_surjective
    (f := algebraMap R S) (show Function.Surjective (algebraMap R S) from hf)
    (bP.symm.toLinearMap ∘ₗ u.hom ∘ₗ bN.toLinearMap)
  have he : l.baseChange S = u.hom := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := bN.surjective x
    rw [← TauCeti.BalancedExtension.tensorProductEquiv_map, hl]
    exact bP.apply_symm_apply _
  refine ⟨ModuleCat.ofHom l, (cancel_mono eP.hom).mp ?_⟩
  refine (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality
    (S := S) (ModuleCat.ofHom l)).trans ?_
  rw [ModuleCat.hom_ofHom, he, ModuleCat.ofHom_hom]
  simp only [u]
  exact Iso.hom_inv_id_assoc eN (g ≫ eP.hom)

section Finsupp

open scoped TensorProduct

variable {R : Type u} {S : Type (max u v)} [CommRing R] [CommRing S] (f : R →+* S) (ι : Type w)

/-- **Extension of scalars of a free module.** Extending the scalars of the free `R`-module
`ι →₀ R` along `f : R →+* S` gives the free `S`-module `ι →₀ S`, by `s ⊗ c ↦ s • f(c)`
(`ModuleCat.extendScalarsFinsuppIso_hom_tmul`). The ring `S` may be in any universe above that of
`R`, so for `R = ℤ` it may be any commutative ring. -/
noncomputable def extendScalarsFinsuppIso :
    (extendScalars f).obj (of R (ι →₀ R)) ≅ of S (ι →₀ S) :=
  letI := Classical.decEq ι
  letI := f.toAlgebra
  extendScalarsAlgebraMapIso (of R (ι →₀ R)) ≪≫
    (TensorProduct.finsuppScalarRight R S S ι).toModuleIso

variable {ι}

/-- `extendScalarsFinsuppIso` sends `s ⊗ c` to `s • f(c)`, where `f(c)` applies `f` to the
coefficients of `c`. -/
@[simp]
theorem extendScalarsFinsuppIso_hom_tmul (s : S) (c : ι →₀ R) :
    (extendScalarsFinsuppIso f ι).hom (s ⊗ₜ[R,f] c) = s • Finsupp.mapRange f (map_zero f) c := by
  let := Classical.decEq ι
  let := f.toAlgebra
  ext i
  -- `f.toAlgebra` makes `algebraMap R S` unfold to `f`, so `s ⊗ₜ[R,f] c` is the tensor
  -- `s ⊗ₜ[R, algebraMap R S] c` on which `extendScalarsAlgebraMapIso_hom_tmul` acts.
  erw [Iso.trans_hom, ModuleCat.comp_apply, extendScalarsAlgebraMapIso_hom_tmul]
  simp [TensorProduct.finsuppScalarRight_apply_tmul_apply, Algebra.smul_def, mul_comm,
    RingHom.algebraMap_toAlgebra]

/-- `extendScalarsFinsuppIso` sends `1 ⊗ c` to `f(c)`. -/
theorem extendScalarsFinsuppIso_hom_one_tmul (c : ι →₀ R) :
    (extendScalarsFinsuppIso f ι).hom ((1 : S) ⊗ₜ[R,f] c) = Finsupp.mapRange f (map_zero f) c := by
  rw [extendScalarsFinsuppIso_hom_tmul, one_smul]

/-- The inverse of `extendScalarsFinsuppIso` sends the basis chain `single i s` to
`s ⊗ single i 1`. -/
@[simp]
theorem extendScalarsFinsuppIso_inv_single (i : ι) (s : S) :
    (extendScalarsFinsuppIso f ι).inv (Finsupp.single i s) = s ⊗ₜ[R,f] Finsupp.single i 1 := by
  have h : (extendScalarsFinsuppIso f ι).hom (s ⊗ₜ[R,f] Finsupp.single i 1) =
      Finsupp.single i s := by
    rw [extendScalarsFinsuppIso_hom_tmul, Finsupp.mapRange_single, map_one, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  rw [← h]
  exact Iso.hom_inv_id_apply _ _

/-- **Naturality of `extendScalarsFinsuppIso`.** An `R`-linear map `φ` of free modules and an
`S`-linear map `ψ` which agree after applying `f` to the coefficients correspond under
`extendScalarsFinsuppIso`: the extension of scalars of `φ` is `ψ`. -/
@[reassoc]
theorem extendScalarsFinsuppIso_hom_naturality {κ : Type w}
    {φ : (ι →₀ R) →ₗ[R] (κ →₀ R)} {ψ : (ι →₀ S) →ₗ[S] (κ →₀ S)}
    (h : ∀ c, Finsupp.mapRange f (map_zero f) (φ c) = ψ (Finsupp.mapRange f (map_zero f) c)) :
    (extendScalars f).map (ofHom φ) ≫ (extendScalarsFinsuppIso f κ).hom =
      (extendScalarsFinsuppIso f ι).hom ≫ ofHom ψ :=
  ExtendScalars.hom_ext fun c ↦ by
    -- `ExtendScalars.hom_ext` states the goal on `1 ⊗ₜ[R] c` with `S`, not
    -- `(restrictScalars f).obj S`, as the left factor, so `ModuleCat.comp_apply` does not rewrite
    -- it. The goal is restated with the composites evaluated and `ExtendScalars.map_tmul`
    -- applied, all of which hold by definition.
    change (extendScalarsFinsuppIso f κ).hom ((1 : S) ⊗ₜ[R,f] φ c) =
      ψ ((extendScalarsFinsuppIso f ι).hom ((1 : S) ⊗ₜ[R,f] c))
    rw [extendScalarsFinsuppIso_hom_one_tmul, extendScalarsFinsuppIso_hom_one_tmul, h]

end Finsupp

section FiniteProjective

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S)

-- With the algebra structure `f.toAlgebra`, `algebraMap R S` is `f` by definition, so
-- `extendScalarsAlgebraMapIso` identifies `(extendScalars f).obj M` with `S ⊗[R] M`, where
-- Mathlib's `Module.Finite.base_change` and `Module.Projective.tensorProduct` apply.

/-- Extension of scalars `S ⊗_{R,f} M` of a finitely generated module is finitely generated. -/
instance finite_extendScalars_obj (M : ModuleCat.{w} R) [Module.Finite R M] :
    Module.Finite S ((extendScalars f).obj M) := by
  let _ : Algebra R S := f.toAlgebra
  exact Module.Finite.equiv (extendScalarsAlgebraMapIso (R := R) (S := S) M).symm.toLinearEquiv

/-- Extension of scalars `S ⊗_{R,f} M` of a finitely presented module is finitely presented. -/
instance finitePresentation_extendScalars_obj (M : ModuleCat.{w} R)
    [Module.FinitePresentation R M] : Module.FinitePresentation S ((extendScalars f).obj M) := by
  let : Algebra R S := f.toAlgebra
  have h : Module.FinitePresentation S ((extendScalars (algebraMap R S)).obj M) :=
    (extendScalarsAlgebraMapIso (R := R) (S := S) M).toLinearEquiv.finitePresentation_iff.mpr
      inferInstance
  simpa only [RingHom.algebraMap_toAlgebra] using h

/-- Extension of scalars `S ⊗_{R,f} M` of a projective module is projective. -/
instance projective_extendScalars_obj (M : ModuleCat.{w} R) [Module.Projective R M] :
    Module.Projective S ((extendScalars f).obj M) := by
  let _ : Algebra R S := f.toAlgebra
  exact Module.Projective.of_equiv
    (extendScalarsAlgebraMapIso (R := R) (S := S) M).symm.toLinearEquiv

/-- Extension of scalars of a free module is free. -/
instance free_extendScalars_obj (M : ModuleCat.{w} R) [Module.Free R M] :
    Module.Free S ((extendScalars f).obj M) := by
  let _ : Algebra R S := f.toAlgebra
  exact Module.Free.of_equiv (extendScalarsAlgebraMapIso (R := R) (S := S) M).symm.toLinearEquiv

/-- The rank after extension of scalars is pulled back along the map on prime spectra. -/
theorem _root_.Module.rankAtStalk_extendScalars_obj (M : ModuleCat.{w} R)
    [Module.Finite R M] [Module.Flat R M] (p : PrimeSpectrum S) :
    Module.rankAtStalk (R := S) ((ModuleCat.extendScalars f).obj M) p =
      Module.rankAtStalk (R := R) M (PrimeSpectrum.comap f p) := by
  let := f.toAlgebra
  exact (congrFun (Module.rankAtStalk_eq_of_equiv
    (ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S) M).toLinearEquiv) p).trans
      (Module.rankAtStalk_baseChange p)

/-- Extension of scalars preserves equality of local rank functions. -/
theorem _root_.Module.rankAtStalk_extendScalars_obj_eq (M N : ModuleCat.{w} R)
    [Module.Finite R M] [Module.Flat R M] [Module.Finite R N] [Module.Flat R N]
    (h : Module.rankAtStalk (R := R) M = Module.rankAtStalk N) :
    Module.rankAtStalk (R := S) ((ModuleCat.extendScalars f).obj M) =
      Module.rankAtStalk (R := S) ((ModuleCat.extendScalars f).obj N) := by
  ext p
  rw [Module.rankAtStalk_extendScalars_obj, Module.rankAtStalk_extendScalars_obj, h]

/-- **Finite projectivity descends along an fpqc covering family.** If `R → ∏ Sᵢ` is faithfully
flat for a finite family of ring maps `fᵢ : R →+* Sᵢ`, and each extension of scalars
`Sᵢ ⊗_{R,fᵢ} M` is a finitely generated projective `Sᵢ`-module, then `M` is a finitely generated
projective `R`-module. -/
theorem finite_and_projective_of_extendScalars_of_faithfullyFlat_pi {ι : Type*} [Finite ι]
    {S : ι → Type*} [∀ i, CommRing (S i)] {f : ∀ i, R →+* S i}
    (hf : (RingHom.pi f).FaithfullyFlat) {M : ModuleCat.{w} R}
    (h : ∀ i, Module.Finite (S i) ((extendScalars (f i)).obj M) ∧
      Module.Projective (S i) ((extendScalars (f i)).obj M)) :
    Module.Finite R M ∧ Module.Projective R M := by
  let (i : ι) : Algebra R (S i) := (f i).toAlgebra
  have := (TauCeti.faithfullyFlat_pi_iff_module f).1 hf
  let e (i : ι) := (extendScalarsAlgebraMapIso (R := R) (S := S i) M).toLinearEquiv
  have (i : ι) : Module.Finite (S i) (TensorProduct R (S i) M) :=
    have := (h i).1
    .equiv (e i)
  have (i : ι) : Module.Projective (S i) (TensorProduct R (S i) M) :=
    have := (h i).2
    .of_equiv (e i)
  exact Module.finite_and_projective_of_tensorProduct_of_faithfullyFlat_pi (B := S)

end FiniteProjective

section Flat

/-- Extension of scalars along a flat algebra is exact, so it preserves finite limits. -/
instance preservesFiniteLimits_extendScalars_algebraMap {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] :
    Limits.PreservesFiniteLimits (extendScalars.{u, u, u} (algebraMap R S)) :=
  preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.2 inferInstance)

open scoped TensorProduct in
/-- Extension of scalars along any ring map `f : R →+* S` carries flat `R`-modules to flat
`S`-modules. The `S`-module `(extendScalars f).obj M` is by definition `S ⊗[R] M` with the algebra
structure `f.toAlgebra`, so this is Mathlib's `Module.Flat.baseChange`. -/
instance flat_extendScalars {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : ModuleCat R) [Module.Flat R M] : Module.Flat S ((extendScalars f).obj M) :=
  letI := f.toAlgebra
  inferInstanceAs (Module.Flat S (S ⊗[R] M))

open scoped TensorProduct in
/-- Extension of scalars along any ring map `f : R →+* S` carries faithfully flat `R`-modules to
faithfully flat `S`-modules. As for `ModuleCat.flat_extendScalars`, `(extendScalars f).obj M` is
by definition `S ⊗[R] M` with the algebra structure `f.toAlgebra`, so this is Mathlib's base
change of faithful flatness. -/
instance faithfullyFlat_extendScalars {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : ModuleCat R) [Module.FaithfullyFlat R M] :
    Module.FaithfullyFlat S ((extendScalars f).obj M) :=
  letI := f.toAlgebra
  inferInstanceAs (Module.FaithfullyFlat S (S ⊗[R] M))

end Flat

section BaseChange

open scoped TensorProduct

-- Mathlib's `ModuleCat.extendRestrictScalarsAdj` relates modules in one universe.
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- **Base change and extension of scalars.** If an `R`-linear map `f : M → N` to an `S`-module
exhibits `N` as the base change of `M` along `R → S`, then its adjoint `S ⊗[R] M → N`,
`s ⊗ m ↦ s • f m`, is an isomorphism of `S`-modules. -/
theorem isIso_extendRestrictScalarsAdj_homEquiv_symm_of_isBaseChange
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    IsIso (((extendRestrictScalarsAdj (algebraMap R S)).homEquiv (of R M) (of S N)).symm
      (ofHom f ≫ (restrictScalarsAlgebraMapIso N).inv)) := by
  have key : (extendScalarsAlgebraMapIso (of R M)).inv ≫
      ((extendRestrictScalarsAdj (algebraMap R S)).homEquiv (of R M) (of S N)).symm
        (ofHom f ≫ (restrictScalarsAlgebraMapIso N).inv) =
      ofHom hf.equiv.toLinearMap := by
    refine hom_ext (LinearMap.ext fun z ↦ ?_)
    induction z using TensorProduct.inductionOn with
    | tmul s m =>
      rw [hom_ofHom, LinearEquiv.coe_toLinearMap, IsBaseChange.equiv_tmul, hom_comp,
        LinearMap.comp_apply, extendScalarsAlgebraMapIso_inv_tmul]
      -- The adjoint of a morphism into a restriction of scalars is Mathlib's
      -- `fromExtendScalars`, which sends `s ⊗ m` to `s • f m`.
      change (ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
        (algebraMap R S) (Y := of S N) (ofHom f ≫
          (restrictScalarsAlgebraMapIso N).inv)).hom
            (s ⊗ₜ[R, algebraMap R S] m) = s • f m
      erw [ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply]
      exact congrArg (fun x : N ↦ s • x)
        (restrictScalarsAlgebraMapIso_inv_apply (R := R) (S := S) N (f m))
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have : IsIso ((extendScalarsAlgebraMapIso (of R M)).inv ≫
      ((extendRestrictScalarsAdj (algebraMap R S)).homEquiv (of R M) (of S N)).symm
        (ofHom f ≫ (restrictScalarsAlgebraMapIso N).inv)) := by
    rw [key]
    exact hf.equiv.toModuleIso.isIso_hom
  exact IsIso.of_isIso_comp_left (extendScalarsAlgebraMapIso _).inv _

end BaseChange

section Cyclic

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S)

/-- In an extension of scalars, `s • (1 ⊗ m) = s ⊗ m`. -/
-- The action is pinned to `(extendScalars f).obj M`: instance search does not find the
-- `S`-module structure on the bare tensor product `S ⊗_{R,f} M`.
theorem ExtendScalars.smul_one_tmul {M : ModuleCat.{w} R} (s : S) (m : M) :
    HSMul.hSMul (α := S) (β := (extendScalars f).obj M) s ((1 : S) ⊗ₜ[R,f] m) = s ⊗ₜ[R,f] m :=
  (ExtendScalars.smul_tmul f s 1 m).trans (congrArg (· ⊗ₜ[R,f] m) (mul_one s))

/-- In the extension of scalars along `f`, `1 ⊗ r • m = f r ⊗ m`. -/
theorem ExtendScalars.one_tmul_smul (M : ModuleCat.{w} R) (r : R) (m : M) :
    (1 : S) ⊗ₜ[R,f] (r • m) = f r ⊗ₜ[R,f] m := by
  -- Mathlib's notation `s ⊗ₜ[R,f] m` is the tensor product taken with the `R`-action
  -- `Module.compHom S f` on `S`, so that instance is installed for `TensorProduct.smul_tmul`.
  -- Under it `r • (1 : S)` is by definition `f r * 1`, which `mul_one` reduces to `f r`.
  -- The proof avoids the adjunction unit `(extendRestrictScalarsAdj f).unit`, which would force
  -- `M` into the universe of `S`.
  let := Module.compHom S f
  exact (TensorProduct.smul_tmul r (1 : S) m).symm.trans (congrArg (· ⊗ₜ[R] m) (mul_one (f r)))

/-- In the extension of scalars along `f` and then `g`, `1 ⊗ (s ⊗ m) = g s ⊗ (1 ⊗ m)`. -/
theorem ExtendScalars.one_tmul_tmul {T : Type*} [CommRing T] (g : S →+* T)
    (M : ModuleCat.{w} R) (s : S) (m : M) :
    TensorProduct.tmul S (M := (restrictScalars g).obj (of T T))
        (N := (extendScalars f).obj M) (1 : T) (s ⊗ₜ[R,f] m) =
      TensorProduct.tmul S (M := (restrictScalars g).obj (of T T))
        (N := (extendScalars f).obj M) (g s) ((1 : S) ⊗ₜ[R,f] m) :=
  -- `s ⊗ m = s • (1 ⊗ m)`, and `s` moves across the outer tensor sign as `g s`.
  (congrArg (fun x : (extendScalars f).obj M ↦ (1 : T) ⊗ₜ[S,g] x)
    (ExtendScalars.smul_one_tmul f s m).symm).trans (ExtendScalars.one_tmul_smul g _ s _)

/-- The extension of scalars of a module generated by `m₀` is generated by `1 ⊗ m₀`. -/
theorem ExtendScalars.span_singleton_one_tmul_eq_top
    {M : ModuleCat.{v} R} {m₀ : M} (h : Submodule.span R {m₀} = ⊤) :
    Submodule.span S ({(1 : S) ⊗ₜ[R,f] m₀} : Set ((extendScalars f).obj M)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ Submodule.mem_span_singleton.mpr ?_
  obtain ⟨s, rfl⟩ := TensorProduct.exists_eq_tmul_of_span_singleton_eq_top h x
  exact ⟨s, ExtendScalars.smul_one_tmul f s m₀⟩

/-- The `f`-semilinear map `m ↦ 1 ⊗ m` from a module to its extension of scalars along `f`. -/
noncomputable def ExtendScalars.oneTmul (M : ModuleCat.{w} R) :
    M →ₛₗ[f] (extendScalars f).obj M where
  toFun m := (1 : S) ⊗ₜ[R,f] m
  map_add' := TensorProduct.tmul_add _
  map_smul' r m :=
    (ExtendScalars.one_tmul_smul f M r m).trans (ExtendScalars.smul_one_tmul f _ m).symm

theorem ExtendScalars.oneTmul_apply (M : ModuleCat.{w} R) (m : M) :
    ExtendScalars.oneTmul f M m = (1 : S) ⊗ₜ[R,f] m := by
  rfl

/-- Extension of scalars of a morphism `g` sends `1 ⊗ m` to `1 ⊗ g m`. -/
@[simp]
theorem ExtendScalars.map_oneTmul {M M' : ModuleCat.{w} R} (g : M ⟶ M') (m : M) :
    ((extendScalars f).map g).hom (ExtendScalars.oneTmul f M m) =
      ExtendScalars.oneTmul f M' (g.hom m) := by
  rw [ExtendScalars.oneTmul_apply, ExtendScalars.oneTmul_apply]
  exact ExtendScalars.map_tmul f g 1 m

/-- The elements `1 ⊗ m` span the extension of scalars. -/
theorem ExtendScalars.span_range_oneTmul (M : ModuleCat.{w} R) :
    Submodule.span S (Set.range (ExtendScalars.oneTmul f M)) = ⊤ := by
  set P := Submodule.span S (Set.range (ExtendScalars.oneTmul f M))
  -- The quotient map by `P` kills every `1 ⊗ m`, hence vanishes.
  have h : ofHom (X := (extendScalars f).obj M) P.mkQ = 0 :=
    ExtendScalars.hom_ext fun m ↦ (Submodule.Quotient.mk_eq_zero P).mpr
      (ExtendScalars.oneTmul_apply f M m ▸ Submodule.subset_span (Set.mem_range_self m))
  have h' := congrArg Hom.hom h
  rw [hom_ofHom, hom_zero] at h'
  rw [← P.ker_mkQ, h', LinearMap.ker_zero]

variable {f} in
/-- For `f I ⊆ I'`, the map `m ↦ 1 ⊗ m` carries `I M` into `I' (S ⊗_{R,f} M)`. -/
theorem ExtendScalars.oneTmul_mem_smul_top {M : ModuleCat.{w} R} {I : Ideal R} {I' : Ideal S}
    (hf : I ≤ I'.comap f) {m : M} (hm : m ∈ (I • ⊤ : Submodule R M)) :
    ExtendScalars.oneTmul f M m ∈ (I' • ⊤ : Submodule S ((extendScalars f).obj M)) :=
  (Submodule.smul_le.mpr fun r hr y _ ↦ by
      rw [Submodule.mem_comap, map_smulₛₗ]
      exact Submodule.smul_mem_smul (hf hr) Submodule.mem_top :
    I • ⊤ ≤ (I' • ⊤ : Submodule S _).comap (ExtendScalars.oneTmul f M)) hm

variable {f} in
/-- For `f I ⊆ I'`, the extension of scalars of a morphism with image in `I N` has image in
`I' (S ⊗_{R,f} N)`. -/
theorem ExtendScalars.range_map_le_smul_top {M N : ModuleCat.{w} R} {I : Ideal R} {I' : Ideal S}
    (hf : I ≤ I'.comap f) {g : M ⟶ N} (hg : LinearMap.range g.hom ≤ I • ⊤) :
    LinearMap.range ((extendScalars f).map g).hom ≤ I' • ⊤ := by
  rw [LinearMap.range_eq_map, ← ExtendScalars.span_range_oneTmul f M, Submodule.map_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, ExtendScalars.map_oneTmul]
  exact ExtendScalars.oneTmul_mem_smul_top hf (hg ⟨m, rfl⟩)

/-- The basis `1 ⊗ bᵢ` of the extension of scalars along `f` of a module with basis `(bᵢ)`. -/
noncomputable def ExtendScalars.basis {M : ModuleCat.{w} R} {ι : Type*}
    (b : Module.Basis ι R M) : Module.Basis ι S ((extendScalars f).obj M) :=
  -- With `S` an `R`-algebra through `f`, the base change `S ⊗[R] M` is `S ⊗_{R,f} M`.
  letI := f.toAlgebra
  b.baseChange S

@[simp]
theorem ExtendScalars.basis_apply {M : ModuleCat.{w} R} {ι : Type*} (b : Module.Basis ι R M)
    (i : ι) : ExtendScalars.basis f b i = ExtendScalars.oneTmul f M (b i) := by
  let := f.toAlgebra
  rw [ExtendScalars.oneTmul_apply]
  exact b.baseChange_apply S i

/-- If an `R`-linear map `g` sends the basis vector `bM i` to `∑ₖ m i k • bN k`, its extension of
scalars along `f` sends `1 ⊗ bM i` to `∑ₖ f (m i k) • (1 ⊗ bN k)`. -/
theorem ExtendScalars.map_basis {M N : ModuleCat.{w} R} {α β : Type*} [Fintype β]
    (bM : Module.Basis α R M) (bN : Module.Basis β R N) (g : M ⟶ N) (m : α → β → R)
    (hg : ∀ i, g.hom (bM i) = ∑ k, m i k • bN k) (i : α) :
    ((extendScalars f).map g).hom (ExtendScalars.basis f bM i) =
      ∑ k, f (m i k) • ExtendScalars.basis f bN k := by
  simp only [ExtendScalars.basis_apply, ExtendScalars.map_oneTmul, hg, map_sum, map_smulₛₗ]

/-- With `S` an `R`-algebra through `f`, the span of `1 ⊗ P` is the base change of `P`. -/
theorem ExtendScalars.span_image_oneTmul_eq_baseChange {M : ModuleCat.{w} R}
    (P : Submodule R M) :
    letI := f.toAlgebra
    Submodule.span S (ExtendScalars.oneTmul f M '' P) = P.baseChange S := by
  let := f.toAlgebra
  rw [Submodule.baseChange_eq_span, Submodule.map_coe]
  -- For `f.toAlgebra`, `(extendScalars f).obj M` is by definition `S ⊗[R] M`, and
  -- `1 ⊗ₜ[R,f] m` is `1 ⊗ₜ[R] m`.
  exact congrArg _ (Set.image_congr fun m _ ↦ ExtendScalars.oneTmul_apply f M m)

/-- For a direct sum decomposition `M = P ⊕ Q`, the extension of scalars along `f` is the direct
sum of the submodules spanned by `1 ⊗ P` and by `1 ⊗ Q`. -/
theorem ExtendScalars.isCompl_span_image_oneTmul {M : ModuleCat.{w} R} {P Q : Submodule R M}
    (h : IsCompl P Q) :
    IsCompl (Submodule.span S (ExtendScalars.oneTmul f M '' P))
      (Submodule.span S (ExtendScalars.oneTmul f M '' Q)) := by
  let := f.toAlgebra
  rw [ExtendScalars.span_image_oneTmul_eq_baseChange,
    ExtendScalars.span_image_oneTmul_eq_baseChange]
  exact h.baseChange S

/-- For a direct summand `P` of `M` with a basis `(bᵢ)`, the elements `1 ⊗ bᵢ` form a basis of the
submodule of the extension of scalars along `f` spanned by `1 ⊗ P`. -/
noncomputable def ExtendScalars.basisSpanImageOneTmul {M : ModuleCat.{w} R} {P Q : Submodule R M}
    (h : IsCompl P Q) {ι : Type*} (b : Module.Basis ι R P) :
    Module.Basis ι S (Submodule.span S (ExtendScalars.oneTmul f M '' P)) :=
  -- `S ⊗ P → S ⊗ M` is injective because `P` is a direct summand, so `S ⊗ P` is its image.
  letI := f.toAlgebra
  (b.baseChange S).map <|
    (LinearEquiv.ofBijective (P.toBaseChange S)
      (DirectSum.IsInternal.toBaseChange_bijective _ h.isInternal_pair 0)).trans
      (LinearEquiv.ofEq _ _ (ExtendScalars.span_image_oneTmul_eq_baseChange f P).symm)

@[simp]
theorem ExtendScalars.coe_basisSpanImageOneTmul_apply {M : ModuleCat.{w} R}
    {P Q : Submodule R M} (h : IsCompl P Q) {ι : Type*} (b : Module.Basis ι R P) (i : ι) :
    (ExtendScalars.basisSpanImageOneTmul f h b i : (extendScalars f).obj M) =
      ExtendScalars.oneTmul f M (b i) := by
  let := f.toAlgebra
  rw [ExtendScalars.basisSpanImageOneTmul, Module.Basis.map_apply, Module.Basis.baseChange_apply]
  -- `LinearEquiv.ofEq` and `Submodule.toBaseChange` act on `1 ⊗ bᵢ` as the identity of elements.
  rfl

/-- The canonical map into scalar extension is injective for a flat module and a
faithful scalar action. -/
theorem ExtendScalars.oneTmul_injective (N : ModuleCat.{w} R) [Algebra R S]
    [FaithfulSMul R S] [Module.Flat R N] :
    Function.Injective (ExtendScalars.oneTmul (algebraMap R S) N) := by
  intro x y he
  rw [ExtendScalars.oneTmul_apply, ExtendScalars.oneTmul_apply] at he
  let i := extendScalarsAlgebraMapIso (R := R) (S := S) N
  apply Module.Flat.tensorProduct_mk_injective R N S
  rw [TensorProduct.mk_apply, TensorProduct.mk_apply]
  apply (ModuleCat.mono_iff_injective i.inv).mp inferInstance
  rw [extendScalarsAlgebraMapIso_inv_tmul, extendScalarsAlgebraMapIso_inv_tmul]
  exact he

end Cyclic

section Comp

/-- The identification `R ⊗_{R} M ≅ M` sends `1 ⊗ m` to `m`. -/
theorem extendScalarsId_hom_app_oneTmul {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (m : M) :
    ((extendScalarsId R).hom.app M).hom (ExtendScalars.oneTmul (RingHom.id R) M m) = m := by
  rw [ExtendScalars.oneTmul_apply]
  exact extendScalarsId_hom_app_one_tmul M m

/-- The identification `R₃ ⊗_{R₁} M ≅ R₃ ⊗_{R₂} (R₂ ⊗_{R₁} M)` sends `1 ⊗ m` to `1 ⊗ (1 ⊗ m)`. -/
theorem extendScalarsComp_hom_app_oneTmul {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing R₃] (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (M : ModuleCat.{u} R₁) (m : M) :
    ((extendScalarsComp f₁₂ f₂₃).hom.app M).hom (ExtendScalars.oneTmul (f₂₃.comp f₁₂) M m) =
      ExtendScalars.oneTmul f₂₃ _ (ExtendScalars.oneTmul f₁₂ M m) := by
  rw [ExtendScalars.oneTmul_apply, ExtendScalars.oneTmul_apply, ExtendScalars.oneTmul_apply]
  exact extendScalarsComp_hom_app_one_tmul f₁₂ f₂₃ M m

end Comp

section Semilinear

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S)

/-- The inverse equivalence of the adjunction `ModuleCat.extendRestrictScalarsAdj f` sends
`1 ⊗ m` to the value of the original morphism at `m`. -/
@[simp]
theorem extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul {M : ModuleCat.{max w v} R}
    {N : ModuleCat.{max w v} S} (g : M ⟶ (restrictScalars f).obj N) (m : M) :
    ((extendRestrictScalarsAdj f).homEquiv M N).symm g ((1 : S) ⊗ₜ[R,f] m) = g m :=
  (extendRestrictScalarsAdj_homEquiv_apply _ m).symm.trans
    (ConcreteCategory.congr_hom (((extendRestrictScalarsAdj f).homEquiv M N).apply_symm_apply g) m)

/-- **Morphisms out of an extension of scalars are semilinear maps.** An `S`-linear map
`φ : S ⊗_{R,f} M → N` corresponds to the `f`-semilinear map `m ↦ φ (1 ⊗ m)`; conversely an
`f`-semilinear map `g : M → N` linearizes to `s ⊗ m ↦ s • g m`. This combines the adjunction
`ModuleCat.extendRestrictScalarsAdj f` with `ModuleCat.semilinearMapAddEquiv f`. -/
noncomputable def extendScalarsHomEquivSemilinearMap (M : ModuleCat.{max w v} R)
    (N : ModuleCat.{max w v} S) : ((extendScalars f).obj M ⟶ N) ≃ (M →ₛₗ[f] N) :=
  ((extendRestrictScalarsAdj f).homEquiv M N).trans (semilinearMapAddEquiv f M N).symm.toEquiv

@[simp]
theorem extendScalarsHomEquivSemilinearMap_apply {M : ModuleCat.{max w v} R}
    {N : ModuleCat.{max w v} S} (φ : (extendScalars f).obj M ⟶ N) (m : M) :
    extendScalarsHomEquivSemilinearMap f M N φ m = φ ((1 : S) ⊗ₜ[R,f] m) :=
  (rfl)

@[simp]
theorem extendScalarsHomEquivSemilinearMap_symm_apply_tmul {M : ModuleCat.{max w v} R}
    {N : ModuleCat.{max w v} S} (g : M →ₛₗ[f] N) (s : S) (m : M) :
    (extendScalarsHomEquivSemilinearMap f M N).symm g (s ⊗ₜ[R,f] m) = s • g m := by
  -- `s • (1 ⊗ m) = s ⊗ m`, stated for `s : S` rather than for the restriction of scalars of `S`.
  have h := (ExtendScalars.smul_tmul f (M := M) s 1 m).trans
    (congrArg (· ⊗ₜ[R,f] m) (mul_one s))
  refine (congrArg _ h.symm).trans
    ((((extendScalarsHomEquivSemilinearMap f M N).symm g).hom.map_smul s _).trans ?_)
  exact congrArg (s • ·) (congrFun (congrArg DFunLike.coe
    ((extendScalarsHomEquivSemilinearMap f M N).apply_symm_apply g)) m)

/-- The linearization of a semilinear map agrees with the original map on `1 ⊗ₜ m`. -/
@[simp high] -- Prefer the direct computation to the general tensor rule followed by `one_smul`.
theorem extendScalarsHomEquivSemilinearMap_symm_apply_one_tmul {M : ModuleCat.{max w v} R}
    {N : ModuleCat.{max w v} S} (g : M →ₛₗ[f] N) (m : M) :
    (extendScalarsHomEquivSemilinearMap f M N).symm g ((1 : S) ⊗ₜ[R,f] m) = g m :=
  (extendScalarsHomEquivSemilinearMap_symm_apply_tmul f g 1 m).trans (one_smul S _)

/-- The linearization of a semilinear map agrees with the original map on `1 ⊗ₜ m`, written with
the bundled map `ModuleCat.ExtendScalars.oneTmul`. -/
@[simp]
theorem extendScalarsHomEquivSemilinearMap_symm_apply_oneTmul {M : ModuleCat.{max w v} R}
    {N : ModuleCat.{max w v} S} (g : M →ₛₗ[f] N) (m : M) :
    ((extendScalarsHomEquivSemilinearMap f M N).symm g).hom
      (ExtendScalars.oneTmul f M m) = g m := by
  rw [ExtendScalars.oneTmul_apply]
  exact extendScalarsHomEquivSemilinearMap_symm_apply_one_tmul f g m

/-- A square with the linearizations of two semilinear maps commutes exactly when
the module morphisms intertwine the original semilinear maps pointwise.

This is not a simp lemma: rewriting to a pointwise condition would prevent subsequent
rewrites by categorical composition lemmas. -/
theorem extendScalars_map_comp_extendScalarsHomEquivSemilinearMap_symm_eq_iff
    {M N : ModuleCat.{max w v} R} {P Q : ModuleCat.{max w v} S}
    (a : M ⟶ N) (b : P ⟶ Q) (F : M →ₛₗ[f] P) (G : N →ₛₗ[f] Q) :
    (extendScalars f).map a ≫ (extendScalarsHomEquivSemilinearMap f N Q).symm G =
      (extendScalarsHomEquivSemilinearMap f M P).symm F ≫ b ↔
        ∀ m, b (F m) = G (a m) := by
  refine ((extendRestrictScalarsAdj f).homEquiv_naturality_right_square_iff a
    (semilinearMapAddEquiv f N Q G) (semilinearMapAddEquiv f M P F) b).trans ?_
  exact (ModuleCat.hom_ext_iff.trans LinearMap.ext_iff).trans (forall_congr' fun _ ↦ eq_comm)

variable {R' S' : Type*} [CommRing R'] [CommRing S'] {f' : R' →+* S'} {σ : R →+* R'}
  {σ' : S →+* S'}

/-- For ring homomorphisms `f : R → S`, `f' : R' → S'`, `σ : R → R'` and `σ' : S → S'` with
`σ' ∘ f = f' ∘ σ`, the extension of scalars of a `σ`-semilinear map `g : M → N`: the
`σ'`-semilinear map `S ⊗_{R,f} M → S' ⊗_{R',f'} N`, `s ⊗ m ↦ σ' s ⊗ g m`. -/
noncomputable def ExtendScalars.mapSemilinear {M : ModuleCat.{w} R} {N : ModuleCat.{w} R'}
    (h : σ'.comp f = f'.comp σ) (g : M →ₛₗ[σ] N) :
    (extendScalars f).obj M →ₛₗ[σ'] (extendScalars f').obj N :=
  -- With `S` an `R`-algebra through `f`, `S ⊗_{R,f} M` is `S ⊗[R] M`.
  letI := f.toAlgebra
  letI := f'.toAlgebra
  LinearMap.baseChangeₛₗ (A := S) (B := S') (τ := σ') g fun r ↦ RingHom.congr_fun h r

section

variable {f} {M : ModuleCat.{w} R} {N : ModuleCat.{w} R'} (h : σ'.comp f = f'.comp σ)
  (g : M →ₛₗ[σ] N)

@[simp]
theorem ExtendScalars.mapSemilinear_tmul (s : S) (m : M) :
    ExtendScalars.mapSemilinear f h g (s ⊗ₜ[R,f] m) = σ' s ⊗ₜ[R',f'] g m :=
  letI := f.toAlgebra
  letI := f'.toAlgebra
  LinearMap.baseChangeₛₗ_tmul (A := S) (B := S') (τ := σ') g (fun r ↦ RingHom.congr_fun h r) s m

@[simp]
theorem ExtendScalars.mapSemilinear_oneTmul (m : M) :
    ExtendScalars.mapSemilinear f h g (ExtendScalars.oneTmul f M m) =
      ExtendScalars.oneTmul f' N (g m) :=
  (ExtendScalars.mapSemilinear_tmul h g 1 m).trans (congrArg (· ⊗ₜ[R',f'] g m) (map_one σ'))

/-- The extension of scalars of the identity, along the identity of `S`, is the identity. -/
@[simp]
theorem ExtendScalars.mapSemilinear_id :
    ExtendScalars.mapSemilinear f ((RingHom.id_comp f).trans (RingHom.comp_id f).symm)
      (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  letI := f.toAlgebra
  (LinearMap.baseChangeₛₗ_eq_baseChange (A := S) _ _).trans LinearMap.baseChange_id

/-- The extensions of scalars of two composable semilinear maps compose to that of the
composite. -/
theorem ExtendScalars.mapSemilinear_comp_mapSemilinear {R'' S'' : Type*} [CommRing R'']
    [CommRing S''] {f'' : R'' →+* S''} {τ : R' →+* R''} {τ' : S' →+* S''} {ρ : R →+* R''}
    {ρ' : S →+* S''} [RingHomCompTriple σ τ ρ] [RingHomCompTriple σ' τ' ρ']
    {P : ModuleCat.{w} R''} (hτ : τ'.comp f' = f''.comp τ) (g' : N →ₛₗ[τ] P) :
    (ExtendScalars.mapSemilinear f' hτ g').comp (ExtendScalars.mapSemilinear f h g) =
      ExtendScalars.mapSemilinear f (σ := ρ) (σ' := ρ') (by
        rw [← RingHomCompTriple.comp_eq (σ₁₂ := σ') (σ₂₃ := τ') (σ₁₃ := ρ'),
          ← RingHomCompTriple.comp_eq (σ₁₂ := σ) (σ₂₃ := τ) (σ₁₃ := ρ), RingHom.comp_assoc, h,
          ← RingHom.comp_assoc, hτ, RingHom.comp_assoc]) (g'.comp g) :=
  letI := f.toAlgebra
  letI := f'.toAlgebra
  letI := f''.toAlgebra
  LinearMap.baseChangeₛₗ_comp_baseChangeₛₗ (A := S) (B := S') (C := S'') g' g
    (fun r ↦ RingHom.congr_fun hτ r) (fun r ↦ RingHom.congr_fun h r)

/-- Extension of scalars preserves a commuting square of two morphisms `p`, `q` and two semilinear
maps `g`, `g'`. -/
theorem ExtendScalars.map_comp_mapSemilinear_of_comm {M' : ModuleCat.{w} R}
    {N' : ModuleCat.{w} R'} {g' : M' →ₛₗ[σ] N'} {p : M ⟶ M'} {q : N ⟶ N'}
    (hpq : q.hom.comp g = g'.comp p.hom) :
    ((extendScalars f').map q).hom.comp (ExtendScalars.mapSemilinear f h g) =
      (ExtendScalars.mapSemilinear f h g').comp ((extendScalars f).map p).hom :=
  letI := f.toAlgebra
  letI := f'.toAlgebra
  LinearMap.baseChange_comp_baseChangeₛₗ_of_comm (A := S) (B := S') (τ := σ') hpq
    fun r ↦ RingHom.congr_fun h r

end

end Semilinear

namespace ExtendScalars

variable {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S']
  {f : R →+* S} {f' : R →+* S'} {σ : S →+* S'} {M : ModuleCat.{w} R}

variable (M) in
/-- The change of the ring in an extension of scalars: the map `S ⊗_{R,f} M → S' ⊗_{R,f'} M`,
`s ⊗ m ↦ σ s ⊗ m`, for `f' = σ ∘ f`. It is semilinear along `σ`. -/
noncomputable def mapRingHom (σ : S →+* S') (h : σ.comp f = f') :
    (extendScalars f).obj M →ₛₗ[σ] (extendScalars f').obj M :=
  mapSemilinear f (σ := RingHom.id R) (h.trans (RingHom.comp_id f').symm) LinearMap.id

/-- The change of the ring sends `1 ⊗ m` to `1 ⊗ m`. -/
@[simp]
theorem mapRingHom_oneTmul (h : σ.comp f = f') (m : M) :
    mapRingHom M σ h (oneTmul f M m) = oneTmul f' M m :=
  by simpa only [mapRingHom, LinearMap.id_apply] using
    mapSemilinear_oneTmul (σ := RingHom.id R) (h.trans (RingHom.comp_id f').symm) LinearMap.id m

/-- The change of the ring sends `s ⊗ m` to `σ s ⊗ m`. -/
@[simp]
theorem mapRingHom_tmul (h : σ.comp f = f') (s : S) (m : M) :
    mapRingHom M σ h (s ⊗ₜ[R,f] m) = σ s ⊗ₜ[R,f'] m :=
  by simpa only [mapRingHom, LinearMap.id_apply] using
    mapSemilinear_tmul (σ := RingHom.id R) (h.trans (RingHom.comp_id f').symm) LinearMap.id s m

/-- The change of the ring along the identity is the identity. -/
@[simp]
theorem mapRingHom_id (x : (extendScalars f).obj M) :
    mapRingHom M (.id S) (RingHom.id_comp f) x = x :=
  LinearMap.congr_fun (mapSemilinear_id (f := f) (M := M)) x

/-- Two changes of the ring compose. The composite `τ ∘ σ` is a variable `υ`, because the maps along
two equal homomorphisms have different types. -/
theorem mapRingHom_mapRingHom {S'' : Type*} [CommRing S''] {τ : S' →+* S''} {υ : S →+* S''}
    {f'' : R →+* S''} (hυ : τ.comp σ = υ) (h : σ.comp f = f') (h' : τ.comp f' = f'')
    (x : (extendScalars f).obj M) :
    mapRingHom M τ h' (mapRingHom M σ h x) =
      mapRingHom M υ (by rw [← hυ, RingHom.comp_assoc, h, h']) x :=
  haveI : RingHomCompTriple σ τ υ := ⟨hυ⟩
  LinearMap.congr_fun (mapSemilinear_comp_mapSemilinear (M := M) (N := M) (P := M)
    (σ := RingHom.id R) (τ := RingHom.id R) (ρ := RingHom.id R) (ρ' := υ)
    (h.trans (RingHom.comp_id f').symm) LinearMap.id
    (h'.trans (RingHom.comp_id f'').symm) LinearMap.id) x

end ExtendScalars

end ModuleCat

namespace RingHom

open CategoryTheory ModuleCat
open scoped TensorProduct ChangeOfRings

/-- Scalar extension of a finite relation cokernel agrees with the cokernel of its
coefficientwise image under a ring homomorphism. -/
theorem nonempty_extendScalars_cokernel_pi_iso
    {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (n m : ℕ)
    (r : (Fin m → S) →ₗ[S] (Fin n → S))
    (rᵢ : (Fin m → R) →ₗ[R] (Fin n → R))
    (hcoeff : ∀ (row : Fin n) (col : Fin m),
      φ (rᵢ (Pi.single col 1) row) = r (Pi.single col 1) row) :
    Nonempty ((extendScalars φ).obj
        (ModuleCat.of R (ULift.{v} ((Fin n → R) ⧸ LinearMap.range rᵢ))) ≅
        ModuleCat.of S
          (ULift.{v} ((Fin n → S) ⧸ LinearMap.range r))) := by
  classical
  let := φ.toAlgebra
  have hmatrix : (LinearMap.toMatrix' rᵢ).map (algebraMap R S) =
      LinearMap.toMatrix' r := by
    ext row col
    exact hcoeff row col
  have hsource : (LinearMap.toMatrix' rᵢ).mulVecLin = rᵢ := LinearMap.mulVecLin_toMatrix' rᵢ
  have htarget : ((LinearMap.toMatrix' rᵢ).map (algebraMap R S)).mulVecLin = r := by
    rw [hmatrix]
    exact LinearMap.mulVecLin_toMatrix' r
  let eQ : S ⊗[R] ((Fin n → R) ⧸ LinearMap.range rᵢ) ≃ₗ[S]
      (Fin n → S) ⧸ LinearMap.range r := by
    have comparison := (LinearMap.toMatrix' rᵢ).cokernelBaseChangeEquiv (S := S)
    rw [hsource, htarget] at comparison
    exact comparison
  let eU := (ULift.moduleEquiv : ULift.{v} ((Fin n → R) ⧸ LinearMap.range rᵢ) ≃ₗ[R]
    ((Fin n → R) ⧸ LinearMap.range rᵢ)).baseChange R S _ _
  let e := eU.trans (eQ.trans ULift.moduleEquiv.symm)
  exact ⟨e.toModuleIso⟩

section Flat

/-- Extension of scalars along a flat ring homomorphism preserves the exactness of short
complexes of modules in any universe. This is the counterpart for extension of scalars of
Mathlib's `ModuleCat.restrictScalars_map_exact`, whose proof it follows. -/
theorem Flat.extendScalars_map_exact {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.Flat) (X : ShortComplex (ModuleCat.{w} R)) (hX : X.Exact) :
    (X.map (extendScalars f)).Exact := by
  -- `algebraize` makes `S` an `R`-algebra through `f` and turns `hf`, which by definition of
  -- `RingHom.Flat` says that this algebra is flat, into the instance `Module.Flat R S`.
  algebraize [f]
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hX ⊢
  -- By definition of `ModuleCat.extendScalars`, the underlying maps of
  -- `(X.map (extendScalars f)).f` and `(X.map (extendScalars f)).g` are `X.f.hom.lTensor S` and
  -- `X.g.hom.lTensor S`.
  exact Module.Flat.lTensor_exact S hX

/-- Extension of scalars along a faithfully flat ring homomorphism reflects the exactness of
short complexes of modules in any universe: the extension of scalars of a short complex is exact
if and only if the short complex is. -/
theorem FaithfullyFlat.extendScalars_map_exact_iff {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] {f : R →+* S} (hf : f.FaithfullyFlat) (X : ShortComplex (ModuleCat.{w} R)) :
    (X.map (extendScalars f)).Exact ↔ X.Exact := by
  -- `algebraize` makes `S` an `R`-algebra through `f` and turns `hf`, which by definition of
  -- `RingHom.FaithfullyFlat` says that this algebra is faithfully flat, into the instance
  -- `Module.FaithfullyFlat R S`.
  algebraize [f]
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  -- By definition of `ModuleCat.extendScalars`, the underlying maps of
  -- `(X.map (extendScalars f)).f` and `(X.map (extendScalars f)).g` are `X.f.hom.lTensor S` and
  -- `X.g.hom.lTensor S`.
  exact Module.FaithfullyFlat.lTensor_exact_iff_exact R S X.f.hom X.g.hom

/-- Extension of scalars along a faithfully flat ring homomorphism reflects the exactness of
homological complexes of modules in any universe, in each degree: the degreewise extension of
scalars of a homological complex is exact in degree `i` if and only if the complex is. -/
theorem FaithfullyFlat.extendScalars_map_exactAt_iff {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] {f : R →+* S} (hf : f.FaithfullyFlat) {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{w} R) c) (i : ι) :
    (((extendScalars f).mapHomologicalComplex c).obj K).ExactAt i ↔ K.ExactAt i :=
  ((extendScalars f).mapHomologicalComplex_obj_exactAt_iff K i).trans <|
    (hf.extendScalars_map_exact_iff (K.sc i)).trans (HomologicalComplex.exactAt_iff K i).symm

/-- Extension of scalars along a flat ring homomorphism preserves homology, for modules in any
universe. -/
theorem Flat.preservesHomology_extendScalars {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] {f : R →+* S} (hf : f.Flat) : (extendScalars.{u, v, w} f).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ hf.extendScalars_map_exact

/-- **Exactness is local for fpqc covering families.** If `R → ∏ Sᵢ` is faithfully flat for a finite
family of ring homomorphisms `fᵢ : R →+* Sᵢ`, then a short complex of `R`-modules is exact if and
only if each of its extensions of scalars along the `fᵢ` is. -/
theorem FaithfullyFlat.forall_extendScalars_map_exact_iff {R : Type u} [CommRing R] {ι : Type*}
    [_root_.Finite ι] {S : ι → Type v} [∀ i, CommRing (S i)] {f : ∀ i, R →+* S i}
    (hf : (RingHom.pi f).FaithfullyFlat) (X : ShortComplex (ModuleCat.{w} R)) :
    (∀ i, (X.map (extendScalars (f i))).Exact) ↔ X.Exact := by
  have hflat := ((TauCeti.faithfullyFlat_pi_iff f).1 hf).1
  have (i : ι) := (hflat i).preservesHomology_extendScalars
  let (i : ι) : Algebra R (S i) := (f i).toAlgebra
  have := (TauCeti.faithfullyFlat_pi_iff_module f).1 hf
  have hJoint : CategoryTheory.JointlyReflectIsomorphisms fun i ↦ extendScalars.{u, v, w} (f i) :=
    ⟨fun φ _ ↦ (ConcreteCategory.isIso_iff_bijective φ).2 <|
      -- By definition, `(extendScalars (f i)).map φ` has underlying map `φ.hom.lTensor (S i)`.
      LinearMap.bijective_of_lTensor_of_faithfullyFlat_pi (P := S) φ.hom fun i ↦
        (ConcreteCategory.isIso_iff_bijective ((extendScalars (f i)).map φ)).1 inferInstance⟩
  exact (hJoint.exact_iff X).symm

end Flat

end RingHom

namespace TauCeti

open CategoryTheory

/-- Extension of scalars along a flat algebra preserves homology, for modules in any universe. -/
instance preservesHomology_extendScalars_algebraMap {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] :
    (ModuleCat.extendScalars.{u, v, w} (algebraMap R S)).PreservesHomology :=
  (RingHom.flat_algebraMap_iff.2 inferInstance).preservesHomology_extendScalars

end TauCeti

namespace HomologicalComplex

open CategoryTheory

variable {R : Type u} (S : Type v) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  {ι : Type*} {c : ComplexShape ι}

open scoped TensorProduct in
/-- **Flat base change of homology.** For a flat `R`-algebra `S`, the homology of the extension of
scalars of a complex `K` of `R`-modules is `S ⊗[R]` the homology of `K`. -/
noncomputable def homologyTensorIso (K : HomologicalComplex (ModuleCat.{w} R) c) (i : ι) :
    ModuleCat.of S (S ⊗[R] K.homology i) ≅
      (((ModuleCat.extendScalars.{u, v, w} (algebraMap R S)).mapHomologicalComplex c).obj
        K).homology i :=
  (ModuleCat.extendScalarsAlgebraMapIso _).symm ≪≫
    ((K.sc i).mapHomologyIso (ModuleCat.extendScalars.{u, v, w} (algebraMap R S))).symm

/-- The identification `HomologicalComplex.homologyTensorIso` identifies `S ⊗[R] H` with the
extension of scalars of `H`, then commutes extension of scalars with homology. -/
theorem homologyTensorIso_hom (K : HomologicalComplex (ModuleCat.{w} R) c) (i : ι) :
    (K.homologyTensorIso S i).hom =
      (ModuleCat.extendScalarsAlgebraMapIso (K.homology i)).inv ≫
        ((K.sc i).mapHomologyIso (ModuleCat.extendScalars.{u, v, w} (algebraMap R S))).inv :=
  (rfl)

/-- **Naturality of flat base change of homology.** Under `HomologicalComplex.homologyTensorIso`,
the map induced on homology by the extension of scalars of a chain map `f` is the base change of
the map induced by `f`. -/
@[reassoc]
theorem homologyTensorIso_hom_naturality {K L : HomologicalComplex (ModuleCat.{w} R) c}
    (f : K ⟶ L) (i : ι) :
    (K.homologyTensorIso S i).hom ≫ homologyMap
        (((ModuleCat.extendScalars.{u, v, w} (algebraMap R S)).mapHomologicalComplex c).map f) i =
      ModuleCat.ofHom ((homologyMap f i).hom.baseChange S) ≫ (L.homologyTensorIso S i).hom := by
  let F := ModuleCat.extendScalars.{u, v, w} (algebraMap R S)
  -- The homology of a complex in degree `i` is that of its short complex there, so this is the
  -- naturality of `ShortComplex.mapHomologyIso` for the short complex map of `f`.
  have h₁ : F.map (homologyMap f i) ≫ ((L.sc i).mapHomologyIso F).inv =
      ((K.sc i).mapHomologyIso F).inv ≫ homologyMap ((F.mapHomologicalComplex c).map f) i :=
    ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ i).map f) F
  rw [homologyTensorIso_hom, homologyTensorIso_hom, Category.assoc, ← h₁,
    ModuleCat.extendScalarsAlgebraMapIso_inv_naturality_assoc]

variable {R : Type u} {T : Type v} [Ring R] [Ring T] (f : R →+* T)

/-- **Restriction of scalars on homology classes.** Restriction of scalars along `f : R →+* T` is
exact, so it commutes with homology, and the class of a cycle `z` of a complex `K` of `T`-modules
goes to the class of `z` in the restricted complex. Followed by the map on homology induced by a
chain map `e` out of the restricted complex, it goes to the class of any cycle `w` whose underlying
element is the image of `z` under `e`. -/
theorem homologyMap_restrictScalars_homologyπ (K : HomologicalComplex (ModuleCat.{w} T) c)
    {L : HomologicalComplex (ModuleCat.{w} R) c}
    (e : ((ModuleCat.restrictScalars.{w} f).mapHomologicalComplex c).obj K ⟶ L) (i : ι)
    (z : K.cycles i) (w : L.cycles i) (h : L.iCycles i w = e.f i (K.iCycles i z)) :
    homologyMap e i
        (((ModuleCat.restrictScalars.{w} f).mapHomologicalComplexCompHomologyFunctorIso c i).inv.app
          K (K.homologyπ i z)) =
      L.homologyπ i w := by
  -- The class of `z` goes to the class of the corresponding cycle of the restricted complex. The
  -- general lemma has `(restrictScalars f).map (K.homologyπ i) z` on the left, which is
  -- `K.homologyπ i z` only by `ModuleCat.restrictScalars.map_apply`; that rewrite cannot fire, as
  -- it would retype the argument of the comparison, so the lemma is restated with this left side.
  have hπ : ((ModuleCat.restrictScalars.{w} f).mapHomologicalComplexCompHomologyFunctorIso
      c i).inv.app K (K.homologyπ i z) =
      (((ModuleCat.restrictScalars.{w} f).mapHomologicalComplex c).obj K).homologyπ i
        (((K.sc i).mapCyclesIso (ModuleCat.restrictScalars.{w} f)).inv z) :=
    Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_apply
      (ModuleCat.restrictScalars.{w} f) c i K z
  rw [hπ, ← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply]
  -- That cycle has underlying element `K.iCycles i z`, restated for the same reason.
  have hz : (((ModuleCat.restrictScalars.{w} f).mapHomologicalComplex c).obj K).iCycles i
      (((K.sc i).mapCyclesIso (ModuleCat.restrictScalars.{w} f)).inv z) = K.iCycles i z :=
    Functor.mapCyclesIso_inv_comp_iCycles_apply (ModuleCat.restrictScalars.{w} f) c i K z
  -- So `e` sends it to `w`, as both have the same underlying element.
  congr 1
  apply moduleCat_iCycles_injective
  rw [moduleCat_iCycles_cyclesMap_apply, hz, h]

end HomologicalComplex
