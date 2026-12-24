/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.DeRham
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Mul
import TauCeti.LinearAlgebra.ExteriorPower.OddSquare
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.DeRham

/-!
# Wedge products of relative algebraic differential forms

For a scheme over a commutative ring, the wedge product of relative forms is induced by
exterior multiplication of the sheaves of forms. The comparison with algebraic differential
forms over affine opens identifies their wedge products. In particular, the sheaf de Rham
differential satisfies the signed Leibniz rule on every open.

See [the Stacks Project, Tag 0FKF](https://stacks.math.columbia.edu/tag/0FKF) for the affine
exterior differential.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

local notation "Ωᶠ" => differentialForms R (X ↘ Spec (CommRingCat.of R))

/-- Wedge product of the sheaves of relative forms, induced by sheaf exterior multiplication. -/
def differentialFormsWedge (i j : ℕ) : Ωᶠ i ⊗ Ωᶠ j ⟶ Ωᶠ (i + j) :=
  SheafOfModules.exteriorPowerMul (R := X.sheaf) (X.relativeDifferentials R) i j

/-- The sheaf wedge product is associative, with the canonical transport of degrees. -/
@[reassoc]
theorem differentialFormsWedge_assoc (i j k : ℕ) :
    (differentialFormsWedge R X i j ▷ Ωᶠ k) ≫ differentialFormsWedge R X (i + j) k =
      (α_ (Ωᶠ i) (Ωᶠ j) (Ωᶠ k)).hom ≫ (Ωᶠ i ◁ differentialFormsWedge R X j k) ≫
        differentialFormsWedge R X i (j + k) ≫
          eqToHom (congrArg (fun n ↦ Ωᶠ n) (Nat.add_assoc i j k).symm) :=
  SheafOfModules.exteriorPowerMul_assoc (R := X.sheaf) (X.relativeDifferentials R) i j k

/-- Transposing the factors of the sheaf wedge introduces the Koszul sign. -/
@[reassoc]
theorem differentialFormsWedge_comm (i j : ℕ) :
    (β_ (Ωᶠ i) (Ωᶠ j)).hom ≫ differentialFormsWedge R X j i =
      (-1 : ℤ) ^ (i * j) •
        (differentialFormsWedge R X i j ≫ eqToHom (congrArg (fun n ↦ Ωᶠ n) (Nat.add_comm i j))) :=
  SheafOfModules.exteriorPowerMul_comm (R := X.sheaf) (X.relativeDifferentials R) i j

/-- The zeroth form sheaf is the left unit for the wedge product. -/
@[reassoc]
theorem differentialFormsWedge_one_mul (i : ℕ) :
    ((differentialFormsZeroIso R (X ↘ Spec (.of R))).inv ▷ Ωᶠ i) ≫
      differentialFormsWedge R X 0 i =
    (λ_ (Ωᶠ i)).hom ≫ eqToHom (congrArg (fun n ↦ Ωᶠ n) (Nat.zero_add i).symm) :=
  SheafOfModules.exteriorPowerMul_one_mul (R := X.sheaf) (X.relativeDifferentials R) i

/-- The zeroth form sheaf is the right unit for the wedge product. -/
@[reassoc]
theorem differentialFormsWedge_mul_one (i : ℕ) :
    (Ωᶠ i ◁ (differentialFormsZeroIso R (X ↘ Spec (.of R))).inv) ≫
      differentialFormsWedge R X i 0 = (ρ_ (Ωᶠ i)).hom :=
  SheafOfModules.exteriorPowerMul_mul_one (R := X.sheaf) (X.relativeDifferentials R) i

/-- Wedge product of sections of relative forms over the same open. -/
def differentialFormsWedgeApp {i j : ℕ} (U : X.Opens) :
    Γ(Ωᶠ i, U) →ₗ[Γ(X, U)] Γ(Ωᶠ j, U) →ₗ[Γ(X, U)] Γ(Ωᶠ (i + j), U) :=
  TensorProduct.curry (((Scheme.Modules.sectionsFunctor U).map
    (differentialFormsWedge R X i j)).hom ∘ₗ
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (Ωᶠ i) (Ωᶠ j)).hom)

/-- The sectionwise wedge is evaluation of the sheaf wedge on a pure tensor. -/
theorem differentialFormsWedgeApp_apply {i j : ℕ} (U : X.Opens)
    (α : Γ(Ωᶠ i, U)) (β : Γ(Ωᶠ j, U)) :
    differentialFormsWedgeApp R X U α β =
      (differentialFormsWedge R X i j).app U (Scheme.Modules.tmulRight (Ωᶠ i) β α) := by
  rw [Scheme.Modules.tmulRight_apply]
  rfl

/-- Restricting a wedge product restricts both factors. -/
@[simp]
theorem map_differentialFormsWedgeApp {i j : ℕ} {U V : X.Opens} (h : V ≤ U)
    (α : Γ(Ωᶠ i, U)) (β : Γ(Ωᶠ j, U)) :
    (Ωᶠ (i + j)).presheaf.map (homOfLE h).op (differentialFormsWedgeApp R X U α β) =
      differentialFormsWedgeApp R X V
        ((Ωᶠ i).presheaf.map (homOfLE h).op α) ((Ωᶠ j).presheaf.map (homOfLE h).op β) := by
  rw [differentialFormsWedgeApp_apply, differentialFormsWedgeApp_apply,
    ← Scheme.Modules.Hom.naturality_apply, Scheme.Modules.map_tmulRight]

/-- Over an affine open, the comparison with ring-theoretic forms preserves wedges. -/
@[simp]
theorem differentialFormsWedgeApp_differentialFormsSectionsEquiv (U : X.affineOpens)
    {i j : ℕ} (α : letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
      DeRham.Forms R Γ(X, U) i) (β : letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
      DeRham.Forms R Γ(X, U) j) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
    differentialFormsWedgeApp R X U.val (differentialFormsSectionsEquiv R X U i α)
        (differentialFormsSectionsEquiv R X U j β) =
      differentialFormsSectionsEquiv R X U (i + j)
        (exteriorPower.wedge Γ(X, U) (KaehlerDifferential R Γ(X, U)) i j α β) := by
  let : Algebra R Γ(X, U) := X.algebraOfOver R U.val
  let e := relativeDifferentialsSectionsEquiv R X U
  have he (n : ℕ) (ω : DeRham.Forms R Γ(X, U) n) :
      differentialFormsSectionsEquiv R X U n ω =
        (X.relativeDifferentials R).exteriorPowerSections U.val n (e.exteriorPower n ω) := by
    -- The comparison ends with transport along the defining equality of the form sheaf.
    have hi : eqToIso (differentialForms_def R X n).symm = Iso.refl (Ωᶠ n) := rfl
    unfold differentialFormsSectionsEquiv
    erw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hi,
      Scheme.Modules.sectionsLinearEquiv_apply, Iso.refl_hom, Scheme.Modules.Hom.id_app,
      ModuleCat.id_apply, Scheme.Modules.exteriorPowerSectionsEquiv_apply]
  erw [differentialFormsWedgeApp_apply, he, he, he]
  unfold differentialFormsWedge
  erw [Scheme.Modules.exteriorPowerMul_app_tmulRight]
  exact congrArg ((X.relativeDifferentials R).exteriorPowerSections U.val (i + j))
    (exteriorPower.wedge_map_apply e.toLinearMap α β)

/-- An odd-degree form wedges with itself to zero over every open, in any characteristic. -/
theorem differentialFormsWedgeApp_self_eq_zero_of_odd {i : ℕ} (hi : Odd i)
    (U : X.Opens) (α : Γ(Ωᶠ i, U)) : differentialFormsWedgeApp R X U α α = 0 := by
  refine Scheme.Modules.sections_ext_of_isAffineOpen fun V hV hVU ↦ ?_
  rw [map_differentialFormsWedgeApp, map_zero]
  let W : X.affineOpens := ⟨V, hV⟩
  let : Algebra R Γ(X, W) := X.algebraOfOver R W.val
  obtain ⟨a, ha⟩ := (differentialFormsSectionsEquiv R X W i).surjective
    ((Ωᶠ i).presheaf.map (homOfLE hVU).op α)
  rw [← ha]
  erw [differentialFormsWedgeApp_differentialFormsSectionsEquiv R X W,
    exteriorPower.wedge_self_eq_zero_of_odd hi, map_zero]

private theorem differentialFormsSectionsEquiv_cast (U : X.affineOpens) {i j : ℕ} (h : i = j)
    (α : letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
      DeRham.Forms R Γ(X, U) i) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
    differentialFormsSectionsEquiv R X U j (cast (congrArg (DeRham.Forms R Γ(X, U)) h) α) =
      (eqToHom (congrArg (fun n ↦ Ωᶠ n) h)).app U.val
        (differentialFormsSectionsEquiv R X U i α) := by
  subst j
  simp [Scheme.Modules.Hom.id_app]

/-- The relative de Rham differential satisfies the graded Leibniz rule on any open. The
first term is transported from degree `(i + 1) + j` to degree `(i + j) + 1`. -/
theorem differentialFormsDApp_wedge {i j : ℕ} (U : X.Opens)
    (α : Γ(Ωᶠ i, U)) (β : Γ(Ωᶠ j, U)) :
    differentialFormsDApp R X (i + j) U (differentialFormsWedgeApp R X U α β) =
      (eqToHom (congrArg (fun n ↦ Ωᶠ n) (Nat.succ_add i j))).app U
        (differentialFormsWedgeApp R X U (differentialFormsDApp R X i U α) β) +
      (-1 : ℤ) ^ i • differentialFormsWedgeApp R X U α (differentialFormsDApp R X j U β) := by
  refine Scheme.Modules.sections_ext_of_isAffineOpen fun V hV hVU ↦ ?_
  simp only [map_differentialFormsDApp R X _ hVU, map_differentialFormsWedgeApp,
    map_add, map_zsmul, ← Scheme.Modules.Hom.naturality_apply]
  -- The second wedge has degree `i + (j + 1)`, definitionally `i + j + 1`.
  erw [map_differentialFormsWedgeApp R X (i := i) (j := j + 1) hVU,
    map_differentialFormsDApp R X j hVU]
  let W : X.affineOpens := ⟨V, hV⟩
  let : Algebra R Γ(X, W) := X.algebraOfOver R W.val
  obtain ⟨a, ha⟩ := (differentialFormsSectionsEquiv R X W i).surjective
    ((Ωᶠ i).presheaf.map (homOfLE hVU).op α)
  obtain ⟨b, hb⟩ := (differentialFormsSectionsEquiv R X W j).surjective
    ((Ωᶠ j).presheaf.map (homOfLE hVU).op β)
  rw [← ha, ← hb]
  erw [differentialFormsWedgeApp_differentialFormsSectionsEquiv R X W,
    differentialFormsDApp_differentialFormsSectionsEquiv R X W,
    differentialFormsDApp_differentialFormsSectionsEquiv R X W,
    differentialFormsDApp_differentialFormsSectionsEquiv R X W,
    differentialFormsWedgeApp_differentialFormsSectionsEquiv R X W,
    differentialFormsWedgeApp_differentialFormsSectionsEquiv R X W]
  let B := Γ(X, W)
  let N := KaehlerDifferential R B
  have hcast (m n : ℕ) (h : m = n) (ω : DeRham.Forms R B m) :
      ((cast (congrArg (DeRham.Forms R B) h) ω : DeRham.Forms R B n) :
        ExteriorAlgebra B N) = (ω : ExteriorAlgebra B N) := by
    subst n
    rfl
  have hd : DeRham.d R B (i + j) (exteriorPower.wedge B N i j a b) =
      cast (congrArg (DeRham.Forms R B) (Nat.succ_add i j))
        (exteriorPower.wedge B N (i + 1) j (DeRham.d R B i a) b) +
      (-1 : ℤ) ^ i • exteriorPower.wedge B N i (j + 1) a (DeRham.d R B j b) := by
    apply Subtype.ext
    -- Read both terms in the exterior algebra, where the transports of degrees disappear.
    erw [AddMemClass.coe_add, hcast _ _ (Nat.succ_add i j),
      Submodule.coe_smul_of_tower, exteriorPower.coe_wedge, exteriorPower.coe_wedge]
    exact DeRham.d_leibniz a b
  rw [hd, map_add, map_zsmul, differentialFormsSectionsEquiv_cast R X W (Nat.succ_add i j)]
  rfl

end

end TauCeti.AlgebraicGeometry
