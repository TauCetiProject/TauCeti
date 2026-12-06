/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Length

import Mathlib.AlgebraicGeometry.OpenImmersion
import TauCeti.Algebra.Module.Equiv.Length

/-!
# Local lengths of scheme-theoretic fibres

The local length of a point in a scheme-theoretic fibre is the length of its stalk as
a module over itself. For the fibre of a map between affine schemes, this is the length
of the appropriate localization of the affine fibre algebra.

The definition and affine comparison adapt AxiomMath/Mordell at revision
`5678849972bbad0fb58362c61b553f413a33c86a`,
`Mordell/AlgebraicGeometry/Norm/FibreMultiplicity.lean`, lines 34–42, and
`Mordell/AlgebraicGeometry/Norm/FibreValues.lean`, lines 155–216 (Apache 2.0).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

/-- The length of the local ring at a point of a scheme-theoretic fibre. -/
noncomputable def fiberStalkLength {X Y : Scheme} (f : X ⟶ Y)
    {y : Y} (x : f.fiber y) : ℕ∞ :=
  Module.length ((f.fiber y).presheaf.stalk x) ((f.fiber y).presheaf.stalk x)

/-- The fibre stalk length is the length of the stalk as a module over itself. -/
theorem fiberStalkLength_eq {X Y : Scheme} (f : X ⟶ Y) {y : Y} (x : f.fiber y) :
    f.fiberStalkLength x =
      Module.length ((f.fiber y).presheaf.stalk x) ((f.fiber y).presheaf.stalk x) := by
  rw [fiberStalkLength]

end AlgebraicGeometry.Scheme.Hom

namespace Ideal

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable (p : Ideal R) [p.IsPrime]

/-- The affine fibre identification intertwines the projection to the source with the map
induced by the right inclusion into the tensor product. -/
theorem fiberToSpecResidueFieldIso_hom_left_comp_spec_map_includeRight :
    (Spec.fiberToSpecResidueFieldIso R S ⟨p, inferInstance⟩).hom.left ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField) (B := S)).toRingHom) =
      (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι ⟨p, inferInstance⟩ := by
  dsimp only [Spec.fiberToSpecResidueFieldIso, Arrow.isoMk']
  refine (congrArg (· ≫ _) (Arrow.isoMk_hom_left _ _ _)).trans ?_
  dsimp only [Iso.trans]
  simp only [Arrow.mk_left, pullback.congrHom_hom, asIso_hom, Category.assoc,
    AlgHom.toRingHom_eq_coe, pullbackSpecIso_hom_snd, limit.lift_π, PullbackCone.mk_pt,
    PullbackCone.mk_π_app, Category.comp_id]
  exact pullbackSymmetry_hom_comp_snd _ _

/-- The point of the scheme-theoretic fibre corresponding to a prime over `p`. -/
noncomputable def primesOverFiberPoint (q : p.primesOver S) :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber ⟨p, inferInstance⟩ :=
  (Spec.fiberToSpecResidueFieldIso R S ⟨p, inferInstance⟩).inv.left (p.primesOverFiberPrime q)

/-- The point of the scheme-theoretic fibre corresponding to a prime over `p` projects back
to that prime in the source scheme. -/
@[simp]
theorem fiberι_apply_primesOverFiberPoint (q : p.primesOver S) :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι (⟨p, inferInstance⟩ : PrimeSpectrum R)
      (p.primesOverFiberPoint q) = (⟨q.val, inferInstance⟩ : PrimeSpectrum S) := by
  let E : (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber ⟨p, inferInstance⟩ ≅
      Spec (.of (p.Fiber S)) :=
    Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R S ⟨p, inferInstance⟩)
  have hEP : E.hom (p.primesOverFiberPoint q) = p.primesOverFiberPrime q := by
    calc
      _ = (E.inv ≫ E.hom) (p.primesOverFiberPrime q) := (Scheme.Hom.comp_apply _ _ _).symm
      _ = _ := congrArg (fun (k : Spec (.of (p.Fiber S)) ⟶ _) => k (p.primesOverFiberPrime q))
        E.inv_hom_id
  rw [← p.fiberToSpecResidueFieldIso_hom_left_comp_spec_map_includeRight (S := S),
    Scheme.Hom.comp_apply]
  -- The left component is the image of the arrow isomorphism under `Arrow.leftFunc`.
  change Spec.map _ (E.hom (p.primesOverFiberPoint q)) = _
  rw [hEP]
  refine (Spec.map_apply
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S).toRingHom)
    (p.primesOverFiberPrime q)).trans ?_
  apply PrimeSpectrum.ext
  rw [PrimeSpectrum.comap_asIdeal, CommRingCat.hom_ofHom]
  exact p.comap_includeRight_primesOverFiberPrime q

/-- The length of the local affine fibre algebra agrees with the stalk length at the
corresponding point of the scheme-theoretic fibre. -/
theorem primesOverFiberLength_eq_fiberStalkLength (q : p.primesOver S) :
    p.primesOverFiberLength q =
      (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberStalkLength
        (p.primesOverFiberPoint q) := by
  let E := Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R S ⟨p, inferInstance⟩)
  let P := p.primesOverFiberPrime q
  have : IsIso (E.inv.stalkMap P) :=
    (isIso_iff_isIso_stalkMap _ |>.mp (inferInstance : IsIso E.inv)).2 P
  let e := (asIso (E.inv.stalkMap P) ≪≫
    Spec.stalkIso (.of (p.Fiber S)) P).commRingCatIsoToRingEquiv
  exact (p.primesOverFiberLength_eq q).trans
    (e.length_self_eq.symm.trans (Scheme.Hom.fiberStalkLength_eq _ _).symm)

end Ideal
