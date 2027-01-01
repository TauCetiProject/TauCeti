/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Class
public import TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus.ClosedSubscheme
public import TauCeti.AlgebraicGeometry.Pullback.Over
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.BaseChange
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# The closed subscheme `φ_c⁻¹(d)`

Let `G` be a proper flat monoid scheme with geometrically integral fibres over a locally Noetherian
base `S`, for instance an abelian scheme, and let `c` and `d` be line bundle classes on `G`. For a
point `a : T ⟶ G` write `φ_c(a)` for the class `t_a^* c ⊗ c⁻¹ ⊗ (a^* c)⁻¹ ⊗ e^* c` on `T ×_S G`,
where `a^* c` and the restriction `e^* c` of `c` to the unit section are pulled back from `T`. This
is the class `t_a^* c ⊗ c⁻¹` normalized to be trivial along the unit section. It is given by the
pairing `TauCeti.AlgebraicGeometry.LineBundleClass.pairing`. This file constructs the closed
subscheme `φ_c⁻¹(d)` of `G` whose points `a` are those with `φ_c(a) = d`, for `d` trivial along the
unit section.

The ideal sheaf of `φ_c⁻¹(d)` is defined for every `d`, as the infimum of the ideals over which the
class `m^* c ⊗ p₁^* c⁻¹ ⊗ p₂^* c⁻¹ ⊗ e^* c ⊗ p₂^* d⁻¹` on `G ×_S G` becomes trivial, with respect to
the first projection (`TauCeti.AlgebraicGeometry.LineBundleClass.trivialLocus`). Only for `d`
trivial along the unit section is it shown here that the closed subscheme represents the condition
`φ_c(a) = d`.

For a group scheme and `d = 1` it is the kernel `K(c)`
(`TauCeti.AlgebraicGeometry.GroupScheme.Mumford.ClosedSubgroup`). Its geometry over `S` is studied
in `TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Fiber.Finite`.

## Main definitions

* `TauCeti.AlgebraicGeometry.LineBundleClass.pairingFiberClass`: the class on `G ×_S G` whose
  restriction to the fibre of the first projection over `a` is `φ_c(a) ⊗ d⁻¹`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.pairingFiberIdeal`: the ideal sheaf of `φ_c⁻¹(d)`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.pairingFiberIdeal_le_ker_iff`: the functor of points of
  `φ_c⁻¹(d)`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.mem_support_pairingFiberIdeal_iff`: the underlying set
  of `φ_c⁻¹(d)`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_map_fst_pairingFiberClass`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.pairingFiberIdeal_pullback_fst`: the formation of
  `pairingFiberClass c d` and of `φ_c⁻¹(d)` commutes with base change.

## References

* D. Mumford, *Abelian Varieties*, §13
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TauCeti.GroupScheme
open scoped MonObj

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {S : Scheme.{u}} {G : Over S} [MonObj G]

/-- The class on `G ×_S G` whose restriction to the fibre of the first projection over a point `a`
of `G` is `φ_c(a) ⊗ d⁻¹`; see `pullback_lift_pairingFiberClass`. -/
noncomputable def pairingFiberClass (c d : LineBundleClass G.left) :
    LineBundleClass (Limits.pullback G.hom G.hom) :=
  mumfordClass G c * (pullback (Limits.pullback.snd G.hom G.hom) d)⁻¹

/-- The defining formula of `pairingFiberClass`. -/
theorem pairingFiberClass_def (c d : LineBundleClass G.left) :
    pairingFiberClass c d =
      mumfordClass G c * (pullback (Limits.pullback.snd G.hom G.hom) d)⁻¹ :=
  (rfl)

/-- For `d = 1` the class `pairingFiberClass c d` is the Mumford class of `c`. -/
@[simp]
theorem pairingFiberClass_one (c : LineBundleClass G.left) :
    pairingFiberClass c 1 = mumfordClass G c := by
  rw [pairingFiberClass_def, pullback_one, inv_one, mul_one]

/-- The ideal sheaf of the closed subscheme `φ_c⁻¹(d)` of `G`. For `d` trivial along the unit
section, a point `a : T ⟶ G` factors through it exactly when `φ_c(a) = d` as classes on `T ×_S G`;
see `pairingFiberIdeal_le_ker_iff`. -/
noncomputable def pairingFiberIdeal (c d : LineBundleClass G.left) : G.left.IdealSheafData :=
  (pairingFiberClass c d).trivialLocus (Limits.pullback.fst G.hom G.hom)

/-- The defining formula of `pairingFiberIdeal`, as a triviality locus for the first projection. -/
theorem pairingFiberIdeal_def (c d : LineBundleClass G.left) :
    c.pairingFiberIdeal d =
      (pairingFiberClass c d).trivialLocus (Limits.pullback.fst G.hom G.hom) :=
  (rfl)

/-- The restriction of `pairingFiberClass c d` along a pair of points `a` and `b` of `G` is
`φ_c(a)(b) ⊗ b^* d⁻¹`. -/
theorem pullback_lift_pairingFiberClass {T : Over S} (a b : T ⟶ G) (c d : LineBundleClass G.left) :
    pullback (CartesianMonoidalCategory.lift a b).left (pairingFiberClass c d) =
      pairing c a b * (pullback b.left d)⁻¹ := by
  have h : pullback (CartesianMonoidalCategory.lift a b).left
      (pullback (Limits.pullback.snd G.hom G.hom) d) = pullback b.left d := by
    rw [pullback_comp, ← Over.snd_left, ← Over.comp_left, lift_snd]
  have h' : pullback (CartesianMonoidalCategory.lift a b).left (mumfordClass G c) =
      pairing c a b := by
    rw [mumfordClass_eq_pairing, pullback_pairing, lift_fst, lift_snd]
  rw [pairingFiberClass_def, pullback_mul, pullback_inv, h, h']

/-- If `d` is trivial along the unit section, then `pairingFiberClass c d` is trivial along the
section `x ↦ (x, 1)` of the first projection. -/
@[simp↓]
theorem pullback_lift_id_unit_pairingFiberClass (c : LineBundleClass G.left)
    {d : LineBundleClass G.left} (hd : pullback η[G].left d = 1) :
    pullback (CartesianMonoidalCategory.lift (𝟙 G) (toUnit G ≫ η[G])).left
      (pairingFiberClass c d) = 1 := by
  have h : pullback (1 : G ⟶ G).left d = 1 := by
    rw [Hom.one_def, Over.comp_left, ← pullback_comp, hd, pullback_one]
  rw [pullback_lift_pairingFiberClass, ← Hom.one_def, pairing_one_right, h, inv_one, mul_one]

open scoped CategoryTheory.Obj in
/-- The formation of `pairingFiberClass c d` commutes with every base change `s : S' ⟶ S`. -/
theorem pullback_map_fst_pairingFiberClass {S' : Scheme.{u}} (s : S' ⟶ S)
    (c d : LineBundleClass G.left) :
    pullback (Limits.pullback.map ((Over.pullback s).obj G).hom ((Over.pullback s).obj G).hom
        G.hom G.hom (Limits.pullback.fst G.hom s) (Limits.pullback.fst G.hom s) s
        Limits.pullback.condition.symm Limits.pullback.condition.symm) (pairingFiberClass c d) =
      pairingFiberClass (G := (Over.pullback s).obj G)
        (pullback (Limits.pullback.fst G.hom s) c) (pullback (Limits.pullback.fst G.hom s) d) := by
  rw [pairingFiberClass_def, pairingFiberClass_def, pullback_mul, pullback_inv,
    pullback_map_fst_mumfordClass, pullback_comp, pullback_comp, Limits.pullback.lift_snd]

variable [IsLocallyNoetherian S] [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom]
  {c d : LineBundleClass G.left}

/-- The functor of points of `φ_c⁻¹(d)`: for `d` trivial along the unit section, a morphism
`a : T ⟶ G` factors through the closed subscheme cut out by `c.pairingFiberIdeal d` exactly when
the class `φ_c(a)` on `T ×_S G` is the pullback of `d`. -/
theorem pairingFiberIdeal_le_ker_iff (hd : pullback η[G].left d = 1) {T : Over S} {a : T ⟶ G} :
    c.pairingFiberIdeal d ≤ a.left.ker ↔
      pairing c (fst T G ≫ a) (snd T G) = pullback (snd T G).left d := by
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have h : a ▷ G = CartesianMonoidalCategory.lift (fst T G ≫ a) (snd T G) := by ext <;> simp
  rw [pairingFiberIdeal_def, trivialLocus_le_ker_iff_of_isPullback (by simp) _
    (pullback_lift_id_unit_pairingFiberClass c hd) (Over.isPullback_whiskerRight a G).flip, h]
  exact (iff_of_eq (congrArg (· = 1) (pullback_lift_pairingFiberClass _ _ c d))).trans
    mul_inv_eq_one

/-- The underlying set of `φ_c⁻¹(d)`, for `d` trivial along the unit section: a point `z` of `G`
lies on it if and only if the class `φ_c(z) ⊗ d⁻¹` on the fibre over `z` of the first projection
`G ×_S G ⟶ G` is trivial. -/
theorem mem_support_pairingFiberIdeal_iff (hd : pullback η[G].left d = 1) {z : G.left} :
    z ∈ (c.pairingFiberIdeal d).support ↔
      pullback ((Limits.pullback.fst G.hom G.hom).fiberι z) (pairingFiberClass c d) = 1 := by
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  rw [pairingFiberIdeal_def, mem_support_trivialLocus_iff (by simp) _
    (pullback_lift_id_unit_pairingFiberClass c hd)]

open scoped CategoryTheory.Obj in
/-- The formation of `φ_c⁻¹(d)` commutes with every base change `s : S' ⟶ S`, for `d` trivial along
the unit section. -/
theorem pairingFiberIdeal_pullback_fst {S' : Scheme.{u}} (s : S' ⟶ S) (c : LineBundleClass G.left)
    (hd : pullback η[G].left d = 1) :
    pairingFiberIdeal (G := (Over.pullback s).obj G)
        (pullback (Limits.pullback.fst G.hom s) c) (pullback (Limits.pullback.fst G.hom s) d) =
      (c.pairingFiberIdeal d).comap (Limits.pullback.fst G.hom s) := by
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  rw [pairingFiberIdeal_def, pairingFiberIdeal_def, ← pullback_map_fst_pairingFiberClass]
  -- The base change in `Over` has the second projection as structure morphism by definition.
  exact (comap_trivialLocus (by simp) _ (pullback_lift_id_unit_pairingFiberClass c hd)
    (IsPullback.pullback_map_fst Limits.pullback.condition.symm
      (IsPullback.of_hasPullback G.hom s).flip)).symm

end TauCeti.AlgebraicGeometry.LineBundleClass
