/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.RingTheory.LocalRing.ResidueField.FiberLength

import Mathlib.AlgebraicGeometry.OpenImmersion
import TauCeti.RingTheory.Length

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

namespace TauCeti

universe u

/-- The length of the local ring at a point of a scheme-theoretic fibre. -/
noncomputable abbrev _root_.AlgebraicGeometry.Scheme.Hom.fiberStalkLength {X Y : Scheme} (f : X ⟶ Y)
    {y : Y} (x : f.fiber y) : ℕ∞ :=
  Module.length ((f.fiber y).presheaf.stalk x) ((f.fiber y).presheaf.stalk x)

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable (p : Ideal R) [p.IsPrime]

/-- The affine fibre identification intertwines the projection to the source with the map
induced by the right inclusion into the tensor product. -/
theorem spec_fiberIso_hom_comp_includeRight :
    (Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R S ⟨p, inferInstance⟩)).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField) (B := S)).toRingHom) =
      (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι ⟨p, inferInstance⟩ := by
  -- Expose the source component of the arrow isomorphism as a composite of pullback maps.
  dsimp only [Functor.mapIso, Arrow.leftFunc, Spec.fiberToSpecResidueFieldIso,
    Arrow.isoMk', Arrow.isoMk, Comma.isoMk, Arrow.Hom.left, Iso.trans]
  simp only [Arrow.mk_left, pullback.congrHom_hom, asIso_hom, Category.assoc,
    AlgHom.toRingHom_eq_coe, pullbackSpecIso_hom_snd, limit.lift_π, PullbackCone.mk_pt,
    PullbackCone.mk_π_app, Category.comp_id]
  exact pullbackSymmetry_hom_comp_snd _ _

/-- The point of the scheme-theoretic fibre corresponding to a prime over `p` projects back
to that prime in the source scheme. -/
theorem fiberι_apply_primesOver (q : p.primesOver S) :
    let E : (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber ⟨p, inferInstance⟩ ≅
      Spec (.of (p.Fiber S)) :=
    Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R S ⟨p, inferInstance⟩)
    let P := PrimeSpectrum.primesOverOrderIsoFiber R S p q
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι ⟨p, inferInstance⟩ (E.inv P) =
      (⟨q.val, inferInstance⟩ : PrimeSpectrum S) := by
  let E : (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber ⟨p, inferInstance⟩ ≅
      Spec (.of (p.Fiber S)) :=
    Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R S ⟨p, inferInstance⟩)
  let e := PrimeSpectrum.primesOverOrderIsoFiber R S p
  let P := e q
  have hEP : E.hom (E.inv P) = P := by
    change (E.inv ≫ E.hom) P = P
    rw [E.inv_hom_id]
    rfl
  change (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι ⟨p, inferInstance⟩
    (E.inv P) = _
  let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let g : Spec (.of (p.Fiber S)) ⟶ Spec (.of S) :=
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField) (B := S)).toRingHom)
  calc
    _ = (E.hom ≫ g) (E.inv P) := congrArg
      (fun (k : f.fiber ⟨p, inferInstance⟩ ⟶ Spec (.of S)) => k (E.inv P))
      (spec_fiberIso_hom_comp_includeRight p).symm
    _ = g P := congrArg g hEP
    _ = _ := by
      apply PrimeSpectrum.ext
      let i : S →ₐ[R] p.Fiber S := Algebra.TensorProduct.includeRight
      change P.asIdeal.comap i.toRingHom = q.val
      calc
        _ = P.asIdeal.comap i := by ext x; rfl
        _ = _ := by
          simpa only [P, e, OrderIso.symm_apply_apply, i] using
            (PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply p P).symm

/-- The length of the local affine fibre algebra agrees with the stalk length at the
corresponding point of the scheme-theoretic fibre. -/
theorem primesOverFiberLength_eq_fiberStalkLength (q : p.primesOver S) :
    let E : (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber ⟨p, inferInstance⟩ ≅
      Spec (.of (p.Fiber S)) :=
    Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R S ⟨p, inferInstance⟩)
    let P := PrimeSpectrum.primesOverOrderIsoFiber R S p q
    primesOverFiberLength p q =
      Scheme.Hom.fiberStalkLength (Spec.map (CommRingCat.ofHom (algebraMap R S))) (E.inv P) := by
  let E : (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber ⟨p, inferInstance⟩ ≅
      Spec (.of (p.Fiber S)) :=
    Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R S ⟨p, inferInstance⟩)
  let P := PrimeSpectrum.primesOverOrderIsoFiber R S p q
  have : IsIso (E.inv.stalkMap P) :=
    (isIso_iff_isIso_stalkMap _ |>.mp (inferInstance : IsIso E.inv)).2 P
  let e := (asIso (E.inv.stalkMap P) ≪≫
    Spec.stalkIso (.of (p.Fiber S)) P).commRingCatIsoToRingEquiv
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let eL : _ →ₛₗ[e.toRingHom] _ :=
    { toFun := e, map_add' := e.map_add, map_smul' := e.map_mul }
  exact (eL.length_eq_of_bijective e.bijective).symm

end TauCeti
