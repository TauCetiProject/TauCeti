/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.AlgebraicGeometry.GroupAction.Transporter
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.AlgClosed
import TauCeti.Topology.NoetherianSpace.Iterate

/-!
# The closed transporter of a subscheme into itself and the stabilizer of its support

Let a group scheme `G` over a field act on a scheme `X` whose underlying space is Noetherian, and
let `D` be a closed subscheme of `X`. The rational points of `G` act on the underlying space of `X`
by translation (`TauCeti.SchemeAction.translationMulAction`). A rational point of the closed
transporter of `D` into itself carries the support of `D` into itself, hence stabilizes it. The
converse fails in general, since the transporter also remembers the scheme structure of `D`.

If the field is algebraically closed, `G` is locally of finite type and the support of `D` has
finite stabilizer, then the transporter has finitely many rational points, so it is finite over the
field, although it may be nonreduced.

## Main results

* `TauCeti.SchemeAction.mem_stabilizer_support_of_transporterIdeal_le_ker`: rational points of the
  closed transporter of `D` into itself stabilize the support of `D`.
* `TauCeti.SchemeAction.isFinite_transporterIdeal_subschemeι_comp_of_finite_stabilizer`: over an
  algebraically closed field, for `G` locally of finite type, the closed transporter of `D` into
  itself is finite as soon as the stabilizer of the support of `D` is.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj Pointwise

universe u

namespace TauCeti.SchemeAction

variable {K : Type u} [Field K] {G X : Over (Spec (.of K))} [GrpObj G] [ModObj G X]
  [TopologicalSpace.NoetherianSpace X.left] (D : X.left.IdealSheafData)

/-- A rational point of the closed transporter of a closed subscheme `D` into itself stabilizes the
support of `D`, provided the underlying space of the scheme acted on is Noetherian. -/
theorem mem_stabilizer_support_of_transporterIdeal_le_ker {g : 𝟙_ (Over (Spec (.of K))) ⟶ G}
    (hg : transporterIdeal G
      (Over.homMk D.subschemeι rfl : Over.mk (D.subschemeι ≫ X.hom) ⟶ X) D ≤ g.left.ker) :
    letI := translationMulAction G X
    g ∈ MulAction.stabilizer (𝟙_ (Over (Spec (.of K))) ⟶ G) (D.support : Set X.left) := by
  let := translationMulAction G X
  have := continuousConstSMul_translationMulAction (G := G) (X := X)
  let Y : Over (Spec (.of K)) := Over.mk (D.subschemeι ≫ X.hom)
  let j : Y ⟶ X := Over.homMk D.subschemeι rfl
  rw [D.support.isClosed.mem_stabilizer_iff_mapsTo_of_noetherianSpace]
  simp only [translationMulAction_smul]
  have h := (transporterIdeal_le_ker_iff_forall_smul G j D g).1 hg (toUnit Y) (𝟙 Y)
  rw [Category.id_comp, ← comp_translation_hom] at h
  have hsupp : ((j ≫ (translation X g).hom).left.ker.support : Set X.left) ⊆ D.support :=
    SetLike.coe_subset_coe.mpr (Scheme.IdealSheafData.support_antitone h)
  rw [Set.mapsTo_iff_image_subset, ← D.range_subschemeι_comp]
  exact (j ≫ (translation X g).hom).left.range_subset_ker_support.trans hsupp

/-- **Finite transporters.** Let a group scheme locally of finite type over an algebraically closed
field act on a scheme with Noetherian underlying space, and let `D` be a closed subscheme whose
support has finite stabilizer. Then the closed transporter of `D` into itself, a closed subscheme
of the group scheme that keeps its nilpotent structure, is finite over the field. -/
theorem isFinite_transporterIdeal_subschemeι_comp_of_finite_stabilizer [IsAlgClosed K]
    [LocallyOfFiniteType G.hom]
    (hfin : letI := translationMulAction G X
      Finite (MulAction.stabilizer (𝟙_ (Over (Spec (.of K))) ⟶ G) (D.support : Set X.left))) :
    IsFinite ((transporterIdeal G
      (Over.homMk D.subschemeι rfl : Over.mk (D.subschemeι ≫ X.hom) ⟶ X) D).subschemeι ≫
        G.hom) := by
  let := translationMulAction G X
  set T := transporterIdeal G (Over.homMk D.subschemeι rfl : Over.mk (D.subschemeι ≫ X.hom) ⟶ X) D
  let i : Over.mk (T.subschemeι ≫ G.hom) ⟶ G := Over.homMk T.subschemeι rfl
  have : Mono i.left := inferInstanceAs (Mono T.subschemeι)
  have : Mono i := Over.mono_of_mono_left i
  -- The rational points of the transporter inject into the stabilizer of the support.
  have : Finite (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (T.subschemeι ≫ G.hom)) :=
    Finite.of_injective (β := MulAction.stabilizer (𝟙_ (Over (Spec (.of K))) ⟶ G)
        (D.support : Set X.left))
      (fun p ↦ ⟨p ≫ i, mem_stabilizer_support_of_transporterIdeal_le_ker D
        (T.ker_subschemeι.symm.le.trans (Scheme.Hom.le_ker_comp p.left T.subschemeι))⟩)
      fun p q hpq ↦ (cancel_mono i).1 (congrArg Subtype.val hpq)
  exact Scheme.Hom.isFinite_of_finite_points _

end TauCeti.SchemeAction
