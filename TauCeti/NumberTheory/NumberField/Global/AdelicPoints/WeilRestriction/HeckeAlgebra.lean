/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactLevel
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction.Level
public import TauCeti.RepresentationTheory.GKModule.CommutingAction
public import TauCeti.RepresentationTheory.HeckeAlgebra.Comap
public import TauCeti.RepresentationTheory.HeckeAlgebra.Pi
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear.HeckeAlgebra
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SphericalCharacter
import TauCeti.RepresentationTheory.Smooth.RestrictedProduct

/-!
# Unramified Hecke algebras under restriction of scalars

Let `E / F` be an extension of number fields and let `G = Spec H` be an affine group scheme over
`E`. At a finite place `v` of `F` one has `(Res_{E/F} G)(F_v) = ∏_{w ∣ v} G(E_w)`. For subgroups
`U_w ≤ G(E_w)` commensurated by `G(E_w)`, such as compact open subgroups, the algebra of Hecke
functions of `(Res_{E/F} G)(F_v)` with respect to `L = ∏_{w ∣ v} U_w` is therefore the tensor
product over `w ∣ v` of those of the pairs `(G(E_w), U_w)`. It is commutative exactly when they all
are, and the product of characters of the factors is a character of it.

For models of `G` and of `Res_{E/F} G` over rings of `S`-integers, the integral points of the second
are the products of those of the first at almost all `v`
(`TauCeti.Algebra.WeilRestriction.eventually_level_eq_localLevel`). So the unramified Hecke algebras
of `Res_{E/F} G` are commutative at almost all places exactly when those of `G` are. In particular
this holds for `G = GL_n`.

Let `π` be an irreducible admissible representation of `G(𝔸_E)` over an algebraically closed field
of characteristic zero, in the sense of a `(𝔤, K)`-module with a commuting action of `G(𝔸_E^f)`, and
suppose that the unramified Hecke algebras of `G` are commutative at almost all places. View `π` as
a representation of `(Res_{E/F} G)(𝔸_F^f) = G(𝔸_E^f)`. Then at almost all `v` it has a spherical
character at `v`, which is the product of its spherical characters at the places `w ∣ v`.

## Main definitions

* `TauCeti.Algebra.WeilRestriction.piTensorHeckeAlgEquiv`: the tensor product decomposition of the
  algebra of Hecke functions at `v`.
* `TauCeti.Algebra.WeilRestriction.piSphericalCharacter`: the product over `w ∣ v` of characters of
  the algebras of Hecke functions at `w`.

## Main results

* `TauCeti.Algebra.WeilRestriction.piTensorHeckeAlgEquiv_eq_comapAlgEquiv`,
  `TauCeti.Algebra.WeilRestriction.piSphericalCharacter_eq_comp`: both definitions in terms of those
  for a product of groups and of the pullback along an isomorphism.
* `TauCeti.Algebra.WeilRestriction.piTensorHeckeAlgEquiv_tprod_indicatorDoubleCoset`,
  `TauCeti.Algebra.WeilRestriction.piSphericalCharacter_indicatorDoubleCoset`: the decomposition and
  the product of characters on indicators of double cosets.
* `TauCeti.Algebra.WeilRestriction.eventually_isMulCommutative_heckeFunctionAlgebra_level_iff`:
  commutativity at almost all places, for `Res_{E/F} G` and for `G`.
* `eventually_isMulCommutative_heckeFunctionAlgebra_level_generalLinear`, in the same namespace: the
  case of `GL_n`.
* `TauCeti.Algebra.WeilRestriction.hasSphericalCharacter_piSphericalCharacter`: the spherical
  character at one place.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.eventually_hasSphericalCharacter_weilRestriction`:
  the spherical characters at almost all places.

## References

* A. Borel, *Automorphic L-functions*, in *Automorphic forms, representations and L-functions*,
  Proc. Sympos. Pure Math. **33**, Part 2 (1979), 27–61, §5.
* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Examples 2.4 and 4.2, pp. 3, 9–10.
-/

public noncomputable section

open Filter IsDedekindDomain NumberField Representation Subgroup.HeckeFunctionAlgebra
open TauCeti.AdelicPoints TauCeti.IntegralModel
open scoped Pointwise RestrictedProduct TensorProduct TauCeti.PointTopology

namespace TauCeti.Algebra.WeilRestriction

section Local

variable {F E H : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [CommRing H] [HopfAlgebra E H] {U : ∀ w, Subgroup (LocalPoints (𝓞 E) E H w)}
  {v : HeightOneSpectrum (𝓞 F)} {L : Subgroup (LocalPoints (𝓞 F) F (WeilRestriction F E H) v)}
  [Fintype {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal}]
  [∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
    IsHeckeTriple (⊤ : Submonoid (LocalPoints (𝓞 E) E H w.val)) (U w.val) (U w.val)]

/-- **Hecke functions under restriction of scalars.** Let `L = ∏_{w ∣ v} U_w` in
`(Res_{E/F} G)(F_v) = ∏_{w ∣ v} G(E_w)`. The algebra of Hecke functions with respect to `L` is the
tensor product over `w ∣ v` of those of the pairs `(G(E_w), U_w)`. The tensor `⨂ f_w` corresponds to
the function `x ↦ ∏ f_w (x_w)`. -/
def piTensorHeckeAlgEquiv (A : Type*) [CommRing A] (hL : L = localLevel F U v) :
    (⨂[A] w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
      (U w.val).HeckeFunctionAlgebra A) ≃ₐ[A] L.HeckeFunctionAlgebra A :=
  (piTensorAlgEquiv (fun w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal} ↦
    U w.val) A).trans (comapAlgEquiv A (localPointsContinuousMulEquiv F E H v).surjective
      (comap_pi_eq_localLevel.trans hL.symm))

variable {A : Type*} [CommRing A]

/-- `piTensorHeckeAlgEquiv` is the decomposition `piTensorAlgEquiv` for the product of the groups
`G(E_w)`, pulled back along `(Res_{E/F} G)(F_v) ≃ ∏_{w ∣ v} G(E_w)`. -/
theorem piTensorHeckeAlgEquiv_eq_comapAlgEquiv (hL : L = localLevel F U v)
    (t : ⨂[A] w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
      (U w.val).HeckeFunctionAlgebra A) :
    piTensorHeckeAlgEquiv A hL t =
      comapAlgEquiv A (localPointsContinuousMulEquiv F E H v).surjective
        (comap_pi_eq_localLevel.trans hL.symm) (piTensorAlgEquiv _ A t) :=
  (rfl)

/-- The function which corresponds to `⨂ f_w` has the value `∏ f_w (x_w)` at `x`. -/
@[simp]
theorem piTensorHeckeAlgEquiv_tprod_apply (hL : L = localLevel F U v)
    (f : ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
      (U w.val).HeckeFunctionAlgebra A) (x : LocalPoints (𝓞 F) F (WeilRestriction F E H) v) :
    piTensorHeckeAlgEquiv A hL (⨂ₜ[A] w, f w) x =
      ∏ w, f w (localPointsContinuousMulEquiv F E H v x w) := by
  simp [piTensorHeckeAlgEquiv_eq_comapAlgEquiv]

/-- The tensor of the indicators of the double cosets `U_w x_w U_w` corresponds to the indicator of
`L x L`. -/
@[simp]
theorem piTensorHeckeAlgEquiv_tprod_indicatorDoubleCoset (hL : L = localLevel F U v)
    (x : LocalPoints (𝓞 F) F (WeilRestriction F E H) v)
    [(ConjAct.toConjAct x • L).IsFiniteRelIndex L] :
    piTensorHeckeAlgEquiv A hL (⨂ₜ[A] w, indicatorDoubleCoset (U w.val) A
      (localPointsContinuousMulEquiv F E H v x w)) = indicatorDoubleCoset L A x := by
  rw [piTensorHeckeAlgEquiv_eq_comapAlgEquiv, piTensorAlgEquiv_tprod_indicatorDoubleCoset]
  -- `comapAlgEquiv` uses the homomorphism underlying `localPointsContinuousMulEquiv F E H v`, whose
  -- value at `x` is by definition that of the isomorphism
  exact comapAlgEquiv_indicatorDoubleCoset A (localPointsContinuousMulEquiv F E H v).surjective
    (comap_pi_eq_localLevel.trans hL.symm) x

omit [Fintype {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal}] in
/-- The algebra of Hecke functions of `(Res_{E/F} G)(F_v)` with respect to `∏_{w ∣ v} U_w` is
commutative exactly when those of all the pairs `(G(E_w), U_w)` are. -/
theorem isMulCommutative_heckeFunctionAlgebra_iff (hL : L = localLevel F U v) :
    IsMulCommutative (L.HeckeFunctionAlgebra A) ↔
      ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
        IsMulCommutative ((U w.val).HeckeFunctionAlgebra A) :=
  (isMulCommutative_iff_of_comap_eq A (localPointsContinuousMulEquiv F E H v).surjective
    (comap_pi_eq_localLevel.trans hL.symm)).trans isMulCommutative_pi_iff

/-- **The product of characters `χ_w`** of the algebras of Hecke functions of the pairs
`(G(E_w), U_w)`, for `w ∣ v`: a character of the algebra of Hecke functions of `(Res_{E/F} G)(F_v)`
with respect to `∏_{w ∣ v} U_w`. -/
def piSphericalCharacter (hL : L = localLevel F U v)
    (χ : ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
      (U w.val).HeckeFunctionAlgebra A →ₐ[A] A) : L.HeckeFunctionAlgebra A →ₐ[A] A :=
  (piCharacter χ).comp (comapAlgEquiv A (localPointsContinuousMulEquiv F E H v).surjective
    (comap_pi_eq_localLevel.trans hL.symm)).symm.toAlgHom

/-- `piSphericalCharacter hL χ` is the character `piCharacter χ` for the product of the groups
`G(E_w)`, carried along `(Res_{E/F} G)(F_v) ≃ ∏_{w ∣ v} G(E_w)`. In this form
`Representation.hasSphericalCharacter_comp_iff` applies to it. -/
theorem piSphericalCharacter_eq_comp (hL : L = localLevel F U v)
    (χ : ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
      (U w.val).HeckeFunctionAlgebra A →ₐ[A] A) :
    piSphericalCharacter hL χ =
      (piCharacter χ).comp (comapAlgEquiv A (localPointsContinuousMulEquiv F E H v).surjective
        (comap_pi_eq_localLevel.trans hL.symm)).symm.toAlgHom :=
  (rfl)

/-- The value of `piSphericalCharacter hL χ` at the function which corresponds to `⨂ f_w` is
`∏ χ_w (f_w)`. -/
@[simp]
theorem piSphericalCharacter_piTensorHeckeAlgEquiv_tprod (hL : L = localLevel F U v)
    (χ : ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
      (U w.val).HeckeFunctionAlgebra A →ₐ[A] A)
    (f : ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
      (U w.val).HeckeFunctionAlgebra A) :
    piSphericalCharacter hL χ (piTensorHeckeAlgEquiv A hL (⨂ₜ[A] w, f w)) = ∏ w, χ w (f w) := by
  simp [piSphericalCharacter_eq_comp, piTensorHeckeAlgEquiv_eq_comapAlgEquiv]

/-- The value of `piSphericalCharacter hL χ` at the function `x ↦ ∏ f_w (x_w)` is
`∏ χ_w (f_w)`. -/
theorem piSphericalCharacter_apply_of_forall_apply_eq_prod (hL : L = localLevel F U v)
    (χ : ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
      (U w.val).HeckeFunctionAlgebra A →ₐ[A] A) {T : L.HeckeFunctionAlgebra A}
    (f : ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
      (U w.val).HeckeFunctionAlgebra A)
    (hT : ∀ x, T x = ∏ w, f w (localPointsContinuousMulEquiv F E H v x w)) :
    piSphericalCharacter hL χ T = ∏ w, χ w (f w) := by
  rw [← piSphericalCharacter_piTensorHeckeAlgEquiv_tprod hL]
  congr 1
  ext x
  rw [hT, piTensorHeckeAlgEquiv_tprod_apply]

/-- The value of `piSphericalCharacter hL χ` at the indicator of `L x L` is the product of the
values of the `χ_w` at the indicators of `U_w x_w U_w`. -/
@[simp]
theorem piSphericalCharacter_indicatorDoubleCoset (hL : L = localLevel F U v)
    (χ : ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
      (U w.val).HeckeFunctionAlgebra A →ₐ[A] A)
    (x : LocalPoints (𝓞 F) F (WeilRestriction F E H) v)
    [(ConjAct.toConjAct x • L).IsFiniteRelIndex L] :
    piSphericalCharacter hL χ (indicatorDoubleCoset L A x) =
      ∏ w, χ w (indicatorDoubleCoset (U w.val) A (localPointsContinuousMulEquiv F E H v x w)) := by
  rw [← piTensorHeckeAlgEquiv_tprod_indicatorDoubleCoset hL x,
    piSphericalCharacter_piTensorHeckeAlgEquiv_tprod]

end Local

section Global

universe u

variable {F E H : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [CommRing H] [HopfAlgebra E H] {S : Set (HeightOneSpectrum (𝓞 F))}
  {T : Set (HeightOneSpectrum (𝓞 E))} (M : SIntegerModel (𝓞 F) F (WeilRestriction F E H) S)
  (N : SIntegerModel (𝓞 E) E H T)

/-- **Commutativity of unramified Hecke algebras under restriction of scalars.** Let `M` be a model
of `Res_{E/F} G` and `N` a model of `G`, away from finite sets of places. The algebras of Hecke
functions of `(Res_{E/F} G)(F_v)` with respect to the integral points of `M` are commutative for
almost all `v` exactly when those of `G(E_w)` with respect to the integral points of `N` are
commutative for almost all `w`. -/
theorem eventually_isMulCommutative_heckeFunctionAlgebra_level_iff (hS : S.Finite)
    (hT : T.Finite) (A : Type*) [CommRing A] :
    (∀ᶠ v in cofinite, IsMulCommutative ((M.level v).HeckeFunctionAlgebra A)) ↔
      ∀ᶠ w in cofinite, IsMulCommutative ((N.level w).HeckeFunctionAlgebra A) := by
  have h : ∀ᶠ v in cofinite, (IsMulCommutative ((M.level v).HeckeFunctionAlgebra A) ↔
      ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
        IsMulCommutative ((N.level w.val).HeckeFunctionAlgebra A)) :=
    (eventually_level_eq_localLevel M N hS hT).mono fun _ hv ↦
      isMulCommutative_heckeFunctionAlgebra_iff hv
  rw [eventually_congr h]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [(HeightOneSpectrum.tendsto_under_cofinite (𝓞 F) (𝓞 E)).eventually h] with w hw
    exact hw ⟨w, inferInstance⟩
  · exact (eventually_comap.1 (h.filter_mono (comap_cofinite_le _))).mono fun v hv w ↦
      hv w.val (HeightOneSpectrum.under_eq_iff_liesOver.2 w.property)

/-- **The unramified Hecke algebras of `Res_{E/F} GL_n` are commutative** at almost all places, for
every model of `Res_{E/F} GL_n` away from a finite set of places. -/
theorem eventually_isMulCommutative_heckeFunctionAlgebra_level_generalLinear {n : ℕ}
    (M : SIntegerModel (𝓞 F) F (WeilRestriction F E (GeneralLinear.coordinateHopfAlgebra E n)) S)
    (hS : S.Finite) (A : Type*) [CommRing A] :
    ∀ᶠ v in cofinite, IsMulCommutative ((M.level v).HeckeFunctionAlgebra A) :=
  (eventually_isMulCommutative_heckeFunctionAlgebra_level_iff M
    (SIntegerModel.generalLinear E n ∅) hS Set.finite_empty A).2 <| .of_forall fun w ↦
      SIntegerModel.isMulCommutative_heckeFunctionAlgebra_level_generalLinear ∅ w A

variable [DecidableEq (HeightOneSpectrum (𝓞 F))] [DecidableEq (HeightOneSpectrum (𝓞 E))]

variable {M N}

/-- **The spherical character at `v` of a representation of `Res_{E/F} G`.** Let `π` be a
representation of `G(𝔸_E^f)` and let `v` be a finite place of `F` at which the integral points of
the model `M` of `Res_{E/F} G` are the product over `w ∣ v` of those of the model `N` of `G`. If the
algebra of Hecke functions at every `w ∣ v` acts on the vectors of `π` fixed by the integral points
of `N` through a character `χ_w`, and the integral points at all `w ∣ v` have a common nonzero fixed
vector, then the algebra at `v` acts through the product of the `χ_w` in the representation of
`(Res_{E/F} G)(𝔸_F^f)` which corresponds to `π`. -/
theorem hasSphericalCharacter_piSphericalCharacter (hS : S.Finite) (hT : T.Finite)
    {v : HeightOneSpectrum (𝓞 F)} (hv : M.level v = localLevel F N.level v)
    [Fintype {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal}]
    {A V : Type*} [CommRing A] [AddCommMonoid V] [Module A V]
    (π : Representation A (FiniteAdelicPoints (𝓞 E) E H) V)
    {χ : ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
      (N.level w.val).HeckeFunctionAlgebra A →ₐ[A] A}
    (hχ : ∀ w, HasSphericalCharacter (N.level w.val)
      (π.comp (((N.restrictedProductContinuousMulEquiv hT).symm :
        (Πʳ w, [LocalPoints (𝓞 E) E H w, N.level w]) →* FiniteAdelicPoints (𝓞 E) E H).comp
          (RestrictedProduct.mulSingleMonoidHom N.level w.val))) (χ w))
    {x : V} (hx : x ≠ 0)
    (hfix : ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
      ∀ g ∈ N.level w.val, π ((N.restrictedProductContinuousMulEquiv hT).symm
        (RestrictedProduct.mulSingle N.level w.val g)) x = x) :
    HasSphericalCharacter (M.level v)
      ((π.comp (finiteAdelicPointsContinuousMulEquiv F E H :
        FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H) →* FiniteAdelicPoints (𝓞 E) E H)).comp
          (((M.restrictedProductContinuousMulEquiv hS).symm :
            (Πʳ v, [LocalPoints (𝓞 F) F (WeilRestriction F E H) v, M.level v]) →*
              FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H)).comp
                (RestrictedProduct.mulSingleMonoidHom M.level v)))
      (piSphericalCharacter hv χ) := by
  classical
  -- the representation of `∏_{w ∣ v} G(E_w)` which corresponds to that of `(Res_{E/F} G)(F_v)`
  let j : (∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
      LocalPoints (𝓞 E) E H w.val) →* FiniteAdelicPoints (𝓞 E) E H :=
    (finiteAdelicPointsContinuousMulEquiv F E H :
      FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H) →* FiniteAdelicPoints (𝓞 E) E H).comp
        ((((M.restrictedProductContinuousMulEquiv hS).symm :
          (Πʳ v, [LocalPoints (𝓞 F) F (WeilRestriction F E H) v, M.level v]) →*
            FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H)).comp
              (RestrictedProduct.mulSingleMonoidHom M.level v)).comp
                (localPointsContinuousMulEquiv F E H v).symm)
  have hj (w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal}) :
      j.comp (MonoidHom.mulSingle _ w) = ((N.restrictedProductContinuousMulEquiv hT).symm :
        (Πʳ w, [LocalPoints (𝓞 E) E H w, N.level w]) →* FiniteAdelicPoints (𝓞 E) E H).comp
          (RestrictedProduct.mulSingleMonoidHom N.level w.val) :=
    MonoidHom.ext fun g ↦ by
      simpa [j] using
        finiteAdelicPointsContinuousMulEquiv_restrictedProductContinuousMulEquiv_symm_mulSingle
          M N hS hT w g
  have hsph : HasSphericalCharacter (Subgroup.pi Set.univ fun w ↦ N.level w.val) (π.comp j)
      (piCharacter χ) := by
    refine hasSphericalCharacter_piCharacter (π.comp j) (fun w ↦ ?_)
      ⟨⟨x, (mem_weightSpace_pi_subtype_one_iff _).2 fun w ↦ ?_⟩, 0, fun h ↦ hx congr(($h).val)⟩
    · rw [MonoidHom.comp_assoc, hj]
      exact hχ w
    · rw [mem_weightSpace_comp_subgroup_subtype_one_iff, MonoidHom.comp_assoc, hj]
      simpa using hfix w
  have := (hasSphericalCharacter_comp_iff (π.comp j)
    (localPointsContinuousMulEquiv F E H v).surjective
      (comap_pi_eq_localLevel.trans hv.symm)).2 hsph
  have hπ : (π.comp j).comp (localPointsContinuousMulEquiv F E H v).toMulEquiv.toMonoidHom =
      (π.comp (finiteAdelicPointsContinuousMulEquiv F E H :
        FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H) →* FiniteAdelicPoints (𝓞 E) E H)).comp
          (((M.restrictedProductContinuousMulEquiv hS).symm :
            (Πʳ v, [LocalPoints (𝓞 F) F (WeilRestriction F E H) v, M.level v]) →*
              FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H)).comp
                (RestrictedProduct.mulSingleMonoidHom M.level v)) := by
    ext y : 1
    simp [j]
  rw [piSphericalCharacter_eq_comp, ← hπ]
  exact this

end Global

end TauCeti.Algebra.WeilRestriction

namespace TauCeti.GKModule.CommutingAction

open TauCeti.Algebra TauCeti.Algebra.WeilRestriction

universe u

variable {F E H : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [CommRing H] [HopfAlgebra E H] {S : Set (HeightOneSpectrum (𝓞 F))}
  {T : Set (HeightOneSpectrum (𝓞 E))}
  [DecidableEq (HeightOneSpectrum (𝓞 F))] [DecidableEq (HeightOneSpectrum (𝓞 E))]
  {k 𝔤 K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {P : GKModule Ad V}

/-- **Spherical characters under restriction of scalars.** Let `k` be algebraically closed of
characteristic zero, and let `P` be irreducible and admissible for the joint action of `𝔤`, `K` and
`G(𝔸_E^f)`. Let `N` be a model of `G` and `M` a model of `Res_{E/F} G`, away from finite sets of
places, and suppose that the algebras of Hecke functions of `G(E_w)` with respect to the integral
points of `N` are commutative for almost all `w`. Then for almost all finite places `v` of `F`:

* the algebra at every `w ∣ v` acts on the vectors fixed by the integral points through a character
  `χ_w`;
* the algebra of `(Res_{E/F} G)(F_v)` acts on the vectors fixed by the integral points of `M`
  through a character `X`, for the action of `(Res_{E/F} G)(𝔸_F^f) = G(𝔸_E^f)`;
* `X` is the product of the `χ_w`: its value at a function `x ↦ ∏ f_w (x_w)` is `∏ χ_w (f_w)`. -/
theorem IsIrreducible.eventually_hasSphericalCharacter_weilRestriction
    {A : CommutingAction P (FiniteAdelicPoints (𝓞 E) E H)} (hA : A.IsIrreducible)
    (hadm : A.IsAdmissible) (M : SIntegerModel (𝓞 F) F (WeilRestriction F E H) S)
    (N : SIntegerModel (𝓞 E) E H T) (hS : S.Finite) (hT : T.Finite)
    (hcomm : ∀ᶠ w in cofinite, IsMulCommutative ((N.level w).HeckeFunctionAlgebra k)) :
    ∀ᶠ v in cofinite,
      ∃ χ : ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
        (N.level w.val).HeckeFunctionAlgebra k →ₐ[k] k,
      ∃ X : (M.level v).HeckeFunctionAlgebra k →ₐ[k] k,
        (∀ w, (A.comp (((N.restrictedProductContinuousMulEquiv hT).symm :
          (Πʳ w, [LocalPoints (𝓞 E) E H w, N.level w]) →* FiniteAdelicPoints (𝓞 E) E H).comp
            (RestrictedProduct.mulSingleMonoidHom N.level w.val))).ρ.HasSphericalCharacter
              (N.level w.val) (χ w)) ∧
        ((A.comp (finiteAdelicPointsContinuousMulEquiv F E H :
          FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H) →* FiniteAdelicPoints (𝓞 E) E H)).comp
            (((M.restrictedProductContinuousMulEquiv hS).symm :
              (Πʳ v, [LocalPoints (𝓞 F) F (WeilRestriction F E H) v, M.level v]) →*
                FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H)).comp
                  (RestrictedProduct.mulSingleMonoidHom M.level v))).ρ.HasSphericalCharacter
                    (M.level v) X ∧
        ∀ (Φ : (M.level v).HeckeFunctionAlgebra k)
          (f : ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
            (N.level w.val).HeckeFunctionAlgebra k),
          (∀ x, Φ x = ∏ᶠ w, f w (localPointsContinuousMulEquiv F E H v x w)) →
            X Φ = ∏ᶠ w, χ w (f w) := by
  have : Algebra.FiniteType E H := N.finiteType
  have := hA.nontrivial
  have := hadm.isSmooth
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  let e := N.restrictedProductContinuousMulEquiv hT
  let τ : Representation k (Πʳ w, [LocalPoints (𝓞 E) E H w, N.level w]) V :=
    A.ρ.comp (e.symm : (Πʳ w, [LocalPoints (𝓞 E) E H w, N.level w]) →* _)
  have : IsSmooth τ := IsSmooth.comp e.symm.continuous
  have h := (hA.eventually_existsUnique_hasSphericalCharacter_level hadm N hT hcomm).and
    (τ.eventually_forall_mem_apply_mulSingle_eq_self x)
  filter_upwards [eventually_level_eq_localLevel M N hS hT, eventually_comap.1 <|
    h.filter_mono (comap_cofinite_le (HeightOneSpectrum.under (𝓞 F)))] with v hv hw
  replace hw (w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal}) :=
    hw w.val (HeightOneSpectrum.under_eq_iff_liesOver.2 w.property)
  have := Fintype.ofFinite {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal}
  choose χ hχ _ using fun w ↦ (hw w).1
  simp only [CommutingAction.comp_ρ] at hχ ⊢
  refine ⟨χ, piSphericalCharacter hv χ, hχ, ?_, fun Φ f hΦ ↦ ?_⟩
  · exact hasSphericalCharacter_piSphericalCharacter hS hT hv A.ρ hχ hx fun w ↦ by
      simpa [τ, e] using (hw w).2
  · rw [finprod_eq_prod_of_fintype]
    exact piSphericalCharacter_apply_of_forall_apply_eq_prod hv χ f fun x ↦
      (hΦ x).trans (finprod_eq_prod_of_fintype _)

end TauCeti.GKModule.CommutingAction
