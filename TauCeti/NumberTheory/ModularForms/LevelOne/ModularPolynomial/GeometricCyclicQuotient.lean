/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Quotient.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Cyclic.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Quotient.WeierstrassIsogeny

/-!
# The modular equation of a cyclic quotient

Over a characteristic-zero field, the modular polynomial vanishes on the j-invariants of an
elliptic curve and its quotient by a cyclic subgroup. We check the equation over the algebraic
closure, where the kernel on points has a generator.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.ModularForm Polynomial

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient

universe u

/-- The j-invariants of an elliptic curve and its cyclic quotient satisfy the classical modular
equation over any field of characteristic zero. -/
theorem aevalAeval_j_toEllipticCurveGeom_modularPolynomial {K : Type u} [Field K] [CharZero K]
    {E : EllipticCurveGeom (Spec (.of K))} {I : E.carrier.IdealSheafData} {N : ℕ} [NeZero N]
    (Q : E.SubgroupQuotient I) (h : E.IsCyclicSubgroup I N) :
    aevalAeval ((Scheme.ΓSpecIso (.of K)).hom E.j)
      ((Scheme.ΓSpecIso (.of K)).hom
        (Q.toEllipticCurveGeom Q.nonempty_pointedWeierstrassAtlas_of_field).j)
      (modularPolynomial N) = 0 := by
  classical
  let L := AlgebraicClosure K
  let i := CommRingCat.ofHom (algebraMap K L)
  let f := Spec.map i
  have hg := E.isPullback_baseChange f
  have h' := h.comap hg (by simp)
  let Q' := h'.quotient
  have hj := Q.appTop_j_toEllipticCurveGeom hg (by simp) Q'
    Q.nonempty_pointedWeierstrassAtlas_of_field Q'.nonempty_pointedWeierstrassAtlas_of_field
  have hmap (x : Γ(Spec (.of K), ⊤)) :
      (algebraMap K L).toIntAlgHom ((Scheme.ΓSpecIso (.of K)).hom x) =
        (Scheme.ΓSpecIso (.of L)).hom (f.appTop x) :=
    (congr($(Scheme.ΓSpecIso_naturality i) x)).symm
  apply (aevalAeval_algHom_apply_eq_zero_iff (algebraMap K L).toIntAlgHom
    (algebraMap K L).injective _ _ _).mp
  rw [hmap, hmap, ← E.j_baseChange f, hj]
  obtain ⟨W, V, _, _, _, _, φ, _, hcyc, hN, hW, hV, -⟩ :=
    Q'.exists_weierstrassIsogeny h' (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [hW, hV, aevalAeval_modularPolynomial_eq_zero_iff_exists_isogeny]
  exact ⟨φ, φ.card_ker_eq_degree.symm.trans hN, hcyc⟩

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient
