/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import TauCeti.RingTheory.LocalRing.RingHom.Basic
public import TauCeti.RingTheory.TowerLimit
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.RingTheory.Jacobson.Ideal

/-!
# Units and residue fields of inverse limits of rings

For a tower of commutative rings whose transition maps reflect units, the projection from its
limit to stage zero also reflects units. Consequently its kernel is contained in the Jacobson
radical. If the transitions are also surjective, every residue field of the limit factors
uniquely through stage zero.

Surjective transitions with elementwise nilpotent kernels satisfy these hypotheses. No uniform
nilpotence exponent, Noetherian hypothesis, or local-ring hypothesis is needed. This is the
ring-theoretic input that allows a uniform bound on residue fibres at stage zero to control all
residue fibres of an inverse limit.

The limit is an arbitrary limiting cone in `CommRingCat`, rather than a new construction of the
inverse-limit ring. Such a cone is a limit in the elementwise sense of `TauCeti.IsRingTowerLimit`
(`CategoryTheory.Limits.IsLimit.isRingTowerLimit`), so unit detection is the general
`TauCeti.IsRingTowerLimit.isLocalHom`, and residue-field descent uses
`RingHom.liftOfSurjective`.

## References

* Stacks Project, More on Algebra, proof of Lemma 15.99.3, Tag 0CQG.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace CategoryTheory.Limits

variable {F : ℕᵒᵖ ⥤ CommRingCat.{u}} {c : Cone F}

/-- A limit cone of a tower of commutative rings exhibits its point as the limit of the tower in the
elementwise sense of `TauCeti.IsRingTowerLimit`, with the successive transitions of the tower. -/
theorem IsLimit.isRingTowerLimit (hc : IsLimit c) :
    TauCeti.IsRingTowerLimit (A := fun n ↦ F.obj (Opposite.op n)) (R := c.pt)
      (fun n ↦ (F.map (homOfLE (Nat.le_succ n)).op).hom)
      (fun n ↦ (c.π.app (Opposite.op n)).hom) where
  comp_eq n := RingHom.ext fun r ↦ c.w_apply (homOfLE (Nat.le_succ n)).op r
  existsUnique x hx := by
    -- A sequence compatible with the successive transitions is a section of the tower.
    have hsec : ∀ {j j' : ℕᵒᵖ} (f : j ⟶ j'), F.map f (x j.unop) = x j'.unop := by
      rintro ⟨n⟩ ⟨m⟩ f
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f.unop)
      induction k with
      | zero => rw [Subsingleton.elim f (𝟙 _), F.map_id]; rfl
      | succ k ih =>
        rw [Subsingleton.elim f ((homOfLE (Nat.le_succ (m + k))).op ≫
          (homOfLE (Nat.le_add_right m k)).op), F.map_comp, CommRingCat.comp_apply]
        exact (congrArg _ (hx (m + k))).trans (ih _)
    let hc' := isLimitOfPreserves (forget CommRingCat) hc
    let s : (F ⋙ forget CommRingCat).sections := ⟨fun j ↦ x j.unop, hsec⟩
    refine ⟨(Types.isLimitEquivSections hc').symm s, fun n ↦ ?_, fun r hr ↦ ?_⟩
    · exact Types.isLimitEquivSections_symm_apply hc' s (Opposite.op n)
    · exact Concrete.isLimit_ext F hc _ _ fun j ↦ (hr j.unop).trans
        (Types.isLimitEquivSections_symm_apply hc' s j).symm

/-- If every successive transition of a ring tower reflects units, so does the projection from
its limit to stage zero. The rings need not be local and the transitions need not be surjective.
-/
theorem IsLimit.isLocalHom_π_app_zero_of_isLocalHom_map (hc : IsLimit c)
    (hF : ∀ n, IsLocalHom (F.map (homOfLE (Nat.le_succ n)).op).hom) :
    IsLocalHom (c.π.app (Opposite.op 0)).hom :=
  hc.isRingTowerLimit.isLocalHom hF 0

/-- The kernel of stage-zero projection is in the Jacobson radical when all successive
transitions reflect units. -/
theorem IsLimit.ker_π_app_zero_le_jacobson_of_isLocalHom_map (hc : IsLimit c)
    (hF : ∀ n, IsLocalHom (F.map (homOfLE (Nat.le_succ n)).op).hom) :
    RingHom.ker (c.π.app (Opposite.op 0)).hom ≤ Ring.jacobson c.pt :=
  hc.isRingTowerLimit.ker_le_jacobson hF 0

/-- For surjective transitions with elementwise nilpotent kernels, the projection from the
limit to stage zero reflects units. Each kernel may have unbounded nilpotence exponents. -/
theorem IsLimit.isLocalHom_π_app_zero_of_isNilpotent_ker (hc : IsLimit c)
    (hsurj : ∀ n, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op))
    (hnil : ∀ n x, (F.map (homOfLE (Nat.le_succ n)).op) x = 0 → IsNilpotent x) :
    IsLocalHom (c.π.app (Opposite.op 0)).hom :=
  hc.isLocalHom_π_app_zero_of_isLocalHom_map fun n ↦
    (F.map (homOfLE (Nat.le_succ n)).op).hom.isLocalHom_of_surjective_of_isNilpotent_ker
      (hsurj n) (hnil n)

/-- The stage-zero projection of a tower with surjective transitions and locally nilpotent
kernels has kernel contained in the Jacobson radical of the limit ring. -/
theorem IsLimit.ker_π_app_zero_le_jacobson_of_isNilpotent_ker (hc : IsLimit c)
    (hsurj : ∀ n, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op))
    (hnil : ∀ n x, (F.map (homOfLE (Nat.le_succ n)).op) x = 0 → IsNilpotent x) :
    RingHom.ker (c.π.app (Opposite.op 0)).hom ≤ Ring.jacobson c.pt := by
  have := hc.isLocalHom_π_app_zero_of_isNilpotent_ker hsurj hnil
  exact (c.π.app (Opposite.op 0)).hom.ker_le_jacobson_of_isLocalHom

/-- Every residue field of the limit of a surjective ring tower whose transitions reflect
units is uniquely a quotient of stage zero, compatibly with the original residue map. -/
theorem IsLimit.existsUnique_comp_π_app_zero_eq_quotientMk_of_isLocalHom_map (hc : IsLimit c)
    (hsurj : ∀ n, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op))
    (hF : ∀ n, IsLocalHom (F.map (homOfLE (Nat.le_succ n)).op).hom)
    (m : Ideal c.pt) [m.IsMaximal] :
    ∃! f : F.obj (Opposite.op 0) →+* c.pt ⧸ m,
      f.comp (c.π.app (Opposite.op 0)).hom = Ideal.Quotient.mk m := by
  have hπ := Concrete.surjective_π_app_zero_of_surjective_map hc hsurj
  have hker : RingHom.ker (c.π.app (Opposite.op 0)).hom ≤ RingHom.ker (Ideal.Quotient.mk m) := by
    rw [Ideal.mk_ker]
    exact (hc.ker_π_app_zero_le_jacobson_of_isLocalHom_map hF).trans
      (Ring.jacobson_le_of_isMaximal m)
  refine ⟨(c.π.app (Opposite.op 0)).hom.liftOfSurjective hπ ⟨Ideal.Quotient.mk m, hker⟩,
    RingHom.liftOfSurjective_comp _ _ _, ?_⟩
  exact fun f hf ↦ (c.π.app (Opposite.op 0)).hom.eq_liftOfSurjective hπ _ hker f hf

/-- Every residue field of the limit of a surjective ring tower with locally nilpotent kernels
factors uniquely through stage zero. The factorization retains the given residue map. -/
theorem IsLimit.existsUnique_comp_π_app_zero_eq_quotientMk_of_isNilpotent_ker (hc : IsLimit c)
    (hsurj : ∀ n, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op))
    (hnil : ∀ n x, (F.map (homOfLE (Nat.le_succ n)).op) x = 0 → IsNilpotent x)
    (m : Ideal c.pt) [m.IsMaximal] :
    ∃! f : F.obj (Opposite.op 0) →+* c.pt ⧸ m,
      f.comp (c.π.app (Opposite.op 0)).hom = Ideal.Quotient.mk m :=
  hc.existsUnique_comp_π_app_zero_eq_quotientMk_of_isLocalHom_map hsurj
    (fun n ↦ (F.map (homOfLE (Nat.le_succ n)).op).hom.isLocalHom_of_surjective_of_isNilpotent_ker
      (hsurj n) (hnil n)) m

end CategoryTheory.Limits
