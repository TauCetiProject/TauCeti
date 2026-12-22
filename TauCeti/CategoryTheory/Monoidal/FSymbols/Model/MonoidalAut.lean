/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Pentagon
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal automorphisms of the identity functor of the model of F-symbols

A natural endomorphism of the identity functor of the model category of F-symbols acts on the
grade-`a` component of every object by one scalar `η a`, the scalar by which it acts on
`TauCeti.FSymbols.Model.simple P a`. A natural automorphism with scalars `η : ι → Rˣ` is monoidal
if and only if `η c = η a * η b` whenever the fusion multiplicity `N_{ab}^c` is not zero. So the
group of monoidal automorphisms of the identity functor is the group of these families, which
depends only on the fusion rules and on `R`.

## Main definitions

* `TauCeti.FusionRules.characterGroup`: the families `η : ι → Rˣ` with `η c = η a * η b` whenever
  `N_{ab}^c ≠ 0`.
* `TauCeti.FSymbols.Model.naturalScalar`: the scalars of a natural endomorphism of the identity.
* `TauCeti.FSymbols.Model.monoidalAutEquiv`: the isomorphism of groups between the monoidal
  automorphisms of the identity functor and `TauCeti.FusionRules.characterGroup`.

## Main results

* `TauCeti.FSymbols.Model.app_apply_eq_diagonal`: a natural endomorphism of the identity is given
  by its scalars.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS (2015), Proposition 4.14.3, p. 84, over a field.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Matrix
open scoped Kronecker

universe u v

namespace TauCeti

namespace FusionRules

variable {ι : Type u}

/-- The group of the families `η` of units of `R`, indexed by the labels, with `η c = η a * η b`
whenever `c` occurs in the product of `a` and `b`. -/
def characterGroup (N : FusionRules ι) (R : Type v) [CommMonoid R] : Subgroup (ι → Rˣ) where
  carrier := {η | ∀ a b c, N.N a b c ≠ 0 → η c = η a * η b}
  one_mem' a b c _ := (mul_one _).symm
  mul_mem' {η θ} hη hθ a b c h := by
    simp only [Pi.mul_apply]
    rw [hη a b c h, hθ a b c h, mul_mul_mul_comm]
  inv_mem' {η} hη a b c h := by
    simp only [Pi.inv_apply]
    rw [hη a b c h, mul_inv]

variable {N : FusionRules ι} {R : Type v} [CommMonoid R]

theorem mem_characterGroup {η : ι → Rˣ} :
    η ∈ N.characterGroup R ↔ ∀ a b c, N.N a b c ≠ 0 → η c = η a * η b :=
  Iff.rfl

/-- The families in `TauCeti.FusionRules.characterGroup` have value `1` at the unit label. -/
theorem characterGroup_apply_unit (η : N.characterGroup R) : η.val N.unit = 1 := by
  have h := η.property N.unit N.unit N.unit (Fin.pos (N.unitLeft N.unit)).ne'
  exact left_eq_mul.1 h

end FusionRules

namespace FSymbols.Model

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} {N : FusionRules ι}

section Natural

variable [CommSemiring R] {P : PreFSymbols R N}

/-- The endomorphism of `X` that multiplies the component of each grade `a` by `η a`. -/
private def scaleHom (η : ι → R) (X : Model P) : X ⟶ X :=
  fun a ↦ diagonal fun _ ↦ η a

private theorem scaleHom_apply (η : ι → R) (X : Model P) (a : ι) :
    scaleHom η X a = diagonal fun _ ↦ η a :=
  rfl

private theorem scaleHom_comp (η θ : ι → R) (X : Model P) :
    scaleHom η X ≫ scaleHom θ X = scaleHom (fun a ↦ η a * θ a) X := by
  ext1 a
  rw [comp_apply, scaleHom_apply, scaleHom_apply, scaleHom_apply, diagonal_mul_diagonal]

private theorem scaleHom_one (X : Model P) : scaleHom (fun _ ↦ (1 : R)) X = 𝟙 X := by
  ext1 a
  rw [scaleHom_apply, id_apply, diagonal_one]

private theorem scaleHom_naturality (η : ι → R) {X Y : Model P} (f : X ⟶ Y) :
    f ≫ scaleHom η Y = scaleHom η X ≫ f := by
  ext a x y
  rw [comp_apply, comp_apply, scaleHom_apply, scaleHom_apply, mul_diagonal, diagonal_mul,
    mul_comm]

/-- The scalars of a natural endomorphism of the identity functor of the model: `naturalScalar α a`
is the scalar by which `α` acts on `simple P a`. -/
def naturalScalar (α : 𝟭 (Model P) ⟶ 𝟭 (Model P)) (a : ι) : R :=
  (show simple P a ⟶ simple P a from α.app (simple P a)) a default default

/-- An endomorphism of `X` that restricts to `g` on the summand of the basis vector `x` acts on `x`
by the scalar of `g`. -/
private theorem apply_eq_of_incl_comp {X : Model P} {f : X ⟶ X} {a : ι} {x : X.basis a}
    {g : simple P a ⟶ simple P a} (h : incl X ⟨a, x⟩ ≫ f = g ≫ incl X ⟨a, x⟩) (y : X.basis a) :
    f a x y = if x = y then g a default default else 0 := by
  have h' := congr_apply h a default y
  rw [comp_apply, comp_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single x,
    Fintype.sum_unique, incl_apply, incl_apply] at h'
  · simpa [eq_comm] using h'
  · intro z _ hz
    simp [incl_apply, hz]
  · simp

private theorem app_eq_scaleHom (α : 𝟭 (Model P) ⟶ 𝟭 (Model P)) (X : Model P) :
    α.app X = scaleHom (naturalScalar α) X := by
  refine hom_ext (X := X) (Y := X) fun a ↦ Matrix.ext fun x y ↦ ?_
  exact (apply_eq_of_incl_comp (X := X) (f := α.app X) (g := α.app (simple P a))
    (α.naturality (incl X ⟨a, x⟩)) y).trans
      (diagonal_apply (fun _ : X.basis a ↦ naturalScalar α a) x y).symm

/-- **Natural endomorphisms of the identity functor of the model are given by scalars**: on the
grade-`a` component of every object, `α` is multiplication by `naturalScalar α a`. -/
theorem app_apply_eq_diagonal (α : 𝟭 (Model P) ⟶ 𝟭 (Model P)) (X : Model P) (a : ι) :
    (show X ⟶ X from α.app X) a = diagonal fun _ ↦ naturalScalar α a :=
  congrFun (app_eq_scaleHom α X) a

/-- Natural endomorphisms of the identity functor of the model with the same scalars are equal. -/
theorem naturalScalar_injective :
    Function.Injective (naturalScalar : (𝟭 (Model P) ⟶ 𝟭 (Model P)) → ι → R) := by
  intro α β h
  ext X : 2
  rw [app_eq_scaleHom, app_eq_scaleHom, h]

@[simp]
theorem naturalScalar_id : naturalScalar (𝟙 (𝟭 (Model P))) = 1 := by
  funext a
  exact one_apply_eq (α := R) (default : (simple P a).basis a)

@[simp]
theorem naturalScalar_comp (α β : 𝟭 (Model P) ⟶ 𝟭 (Model P)) :
    naturalScalar (α ≫ β) = naturalScalar α * naturalScalar β := by
  funext a
  have h : (α ≫ β).app (simple P a) =
      scaleHom (naturalScalar α) (simple P a) ≫ scaleHom (naturalScalar β) (simple P a) := by
    rw [NatTrans.comp_app, app_eq_scaleHom, app_eq_scaleHom]
  rw [scaleHom_comp] at h
  exact (congr_apply (X := simple P a) (Y := simple P a) h a default default).trans
    (diagonal_apply_eq _ _)

/-- The natural automorphism of the identity functor given by a family of units. -/
private def scaleIso (η : ι → Rˣ) : 𝟭 (Model P) ≅ 𝟭 (Model P) :=
  NatIso.ofComponents (fun X ↦
    { hom := scaleHom (fun a ↦ (η a : R)) X
      inv := scaleHom (fun a ↦ (↑(η a)⁻¹ : R)) X
      hom_inv_id := by
        refine (scaleHom_comp _ _ X).trans ?_
        simp only [Units.mul_inv]
        exact scaleHom_one X
      inv_hom_id := by
        refine (scaleHom_comp _ _ X).trans ?_
        simp only [Units.inv_mul]
        exact scaleHom_one X })
    fun f ↦ scaleHom_naturality _ f

private theorem naturalScalar_scaleIso (η : ι → Rˣ) (a : ι) :
    naturalScalar (scaleIso (P := P) η).hom a = η a :=
  diagonal_apply_eq _ _

/-- The tensor product of two scalings multiplies the summand of the grades `a` and `b` by
`η a * η b`. -/
private theorem scaleHom_tensorHom_scaleHom_apply (η : ι → R) (X Y : Model P) (c : ι) :
    (scaleHom η X ⊗ₘ scaleHom η Y) c =
      diagonal fun p : Σ a b, X.basis a × Y.basis b × Fin (N.N a b c) ↦ η p.1 * η p.2.1 := by
  rw [tensorHom_apply]
  simp only [scaleHom_apply, ← diagonal_one, diagonal_kronecker_diagonal, mul_one,
    blockDiagonal'_diagonal]

end Natural

section Monoidal

variable [CommRing R] {P : FSymbols R N}

private theorem scaleHom_tensorObj_eq_iff (η : ι → Rˣ) :
    (∀ X Y : Model P.toPreFSymbols, scaleHom (fun a ↦ (η a : R)) (X ⊗ Y) =
      scaleHom (fun a ↦ (η a : R)) X ⊗ₘ scaleHom (fun a ↦ (η a : R)) Y) ↔
      η ∈ N.characterGroup R := by
  refine ⟨fun h a b c hc ↦ ?_, fun hη X Y ↦ ?_⟩
  · have h' := congrFun (h (simple P.toPreFSymbols a) (simple P.toPreFSymbols b)) c
    have h'' := (scaleHom_apply _ _ _).symm.trans
      (h'.trans (scaleHom_tensorHom_scaleHom_apply _ _ _ c))
    have := congrFun (diagonal_injective h'') ⟨a, b, default, default, ⟨0, Nat.pos_of_ne_zero hc⟩⟩
    exact Units.ext (by simpa using this)
  · ext1 c
    refine (scaleHom_apply _ _ _).trans
      (Eq.trans ?_ (scaleHom_tensorHom_scaleHom_apply _ X Y c).symm)
    refine congrArg diagonal (funext fun ⟨a, b, x, y, i⟩ ↦ ?_)
    rw [hη a b c (Fin.pos i).ne', Units.val_mul]

private theorem isMonoidal_iff (α : 𝟭 (Model P.toPreFSymbols) ≅ 𝟭 (Model P.toPreFSymbols))
    (η : ι → Rˣ) (hη : ∀ a, naturalScalar α.hom a = η a) :
    NatTrans.IsMonoidal α.hom ↔ η ∈ N.characterGroup R := by
  have happ (X : Model P.toPreFSymbols) : α.hom.app X = scaleHom (fun a ↦ (η a : R)) X := by
    rw [app_eq_scaleHom, funext hη]
  rw [← scaleHom_tensorObj_eq_iff (P := P)]
  refine ⟨fun h X Y ↦ ?_, fun h ↦ .of_tensor _ fun X Y ↦ ?_⟩
  · have := h.tensor X Y
    rw [Functor.LaxMonoidal.id_μ, happ, happ, happ] at this
    exact (Category.id_comp _).symm.trans (this.trans (Category.comp_id _))
  · rw [Functor.LaxMonoidal.id_μ, happ, happ, happ]
    exact (Category.id_comp _).trans ((h X Y).trans (Category.comp_id _).symm)

/-- The scalars of an automorphism of the identity functor, as units. -/
private def autScalar (α : 𝟭 (Model P.toPreFSymbols) ≅ 𝟭 (Model P.toPreFSymbols)) (a : ι) : Rˣ where
  val := naturalScalar α.hom a
  inv := naturalScalar α.inv a
  val_inv := by
    rw [← Pi.mul_apply, ← naturalScalar_comp, α.hom_inv_id, naturalScalar_id, Pi.one_apply]
  inv_val := by
    rw [← Pi.mul_apply, ← naturalScalar_comp, α.inv_hom_id, naturalScalar_id, Pi.one_apply]

/-- The monoidal automorphism of the identity functor with given scalars. -/
private def autOfScalar (η : N.characterGroup R) :
    Aut (LaxMonoidalFunctor.of (𝟭 (Model P.toPreFSymbols))) :=
  -- The instance argument of `isoMk` is stated for `(LaxMonoidalFunctor.of (𝟭 _)).toFunctor`,
  -- whose lax monoidal structure is that of `𝟭 _` only up to unfolding, so it is given explicitly.
  Aut.of (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ (scaleIso η.val)
    (by exact (isMonoidal_iff _ _ (naturalScalar_scaleIso η.val)).2 η.property))

private theorem naturalScalar_autOfScalar (η : N.characterGroup R) (a : ι) :
    naturalScalar (LaxMonoidalFunctor.forgetAut _ (autOfScalar (P := P) η)).asIso.hom a =
      η.val a := by
  rw [LaxMonoidalFunctor.forgetAut_apply_asIso_hom]
  exact naturalScalar_scaleIso η.val a

/-- **The monoidal automorphisms of the identity functor of the model of F-symbols** are the
families `η : ι → Rˣ` with `η c = η a * η b` whenever `N_{ab}^c ≠ 0`. An automorphism corresponds to
its scalars on the simple objects. -/
def monoidalAutEquiv :
    Aut (LaxMonoidalFunctor.of (𝟭 (Model P.toPreFSymbols))) ≃* N.characterGroup R where
  toFun u := ⟨autScalar (LaxMonoidalFunctor.forgetAut _ u).asIso,
    (isMonoidal_iff _ _ fun _ ↦ rfl).1 inferInstance⟩
  invFun := autOfScalar
  left_inv u := LaxMonoidalFunctor.forgetAut_injective _ <| Aut.ext <| Iso.ext <|
    naturalScalar_injective <| funext fun a ↦ naturalScalar_autOfScalar _ a
  right_inv η := Subtype.ext (funext fun a ↦ Units.ext (naturalScalar_autOfScalar η a))
  map_mul' u v := by
    refine Subtype.ext (funext fun a ↦ Units.ext ?_)
    have h : naturalScalar (LaxMonoidalFunctor.forgetAut _ (u * v)).asIso.hom a =
        naturalScalar (LaxMonoidalFunctor.forgetAut _ u).asIso.hom a *
          naturalScalar (LaxMonoidalFunctor.forgetAut _ v).asIso.hom a := by
      rw [map_mul, Aut.mul_asIso, Iso.trans_hom, naturalScalar_comp, Pi.mul_apply, mul_comm]
    exact h

/-- The family of a monoidal automorphism of the identity functor is given by its scalars. -/
@[simp]
theorem monoidalAutEquiv_apply_val
    (u : Aut (LaxMonoidalFunctor.of (𝟭 (Model P.toPreFSymbols)))) (a : ι) :
    ((monoidalAutEquiv u).val a : R) =
      naturalScalar (LaxMonoidalFunctor.forgetAut _ u).asIso.hom a :=
  (rfl)

/-- The monoidal automorphism given by a family `η` has the scalars `η`. -/
@[simp]
theorem naturalScalar_monoidalAutEquiv_symm (η : N.characterGroup R) (a : ι) :
    naturalScalar (LaxMonoidalFunctor.forgetAut _
      ((monoidalAutEquiv (P := P)).symm η)).asIso.hom a = η.val a :=
  naturalScalar_autOfScalar η a

end Monoidal

end FSymbols.Model

end TauCeti
