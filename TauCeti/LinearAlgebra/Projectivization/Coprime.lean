/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.Ideal.Operations
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Coprime
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Projectivization.Reduction

/-!
# Coprime representatives of points of the projective line

Let `R` be a commutative ring with fraction field `K`. A *coprime representative* of a point of
the projective line `ℙ¹(K) = ℙ(K²)` is a pair `(a, b)` of coprime elements of `R` whose image in
`K²` represents the point. The coordinates of a coprime pair generate the unit ideal, so two
coprime representatives of the same point differ by a unit of `R`
(`Projectivization.mk_algebraMap_comp_eq_mk_iff_of_span_range_eq_top`). When `R` is a Bézout
domain, for instance a principal ideal domain, every point has a coprime representative: clear the
denominators of any representative and divide by the gcd of its coordinates.

Over `ℤ` these are the reduced fractions `a / b`, and they are how the cusps of congruence
subgroups of `GL₂(R)` are parametrised.

## Main results

* `Projectivization.mk_algebraMap_comp_eq_mk_iff_of_isCoprime`: two coprime representatives
  define the same point exactly when they differ by a unit of `R`.
* `Projectivization.exists_isCoprime_mk_algebraMap_comp_eq`: over a Bézout domain every point of
  `ℙ¹(K)` has a coprime representative.
* `Projectivization.orbitRel_map_mk_iff_of_isCoprime`: two points with coprime representatives `v`
  and `w` are in one orbit of the image of a subgroup `Γ` of `GL₂(R)` exactly when some `γ ∈ Γ`
  carries `v` to a unit multiple of `w`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-- **Coprime representatives are unique up to a unit.** Two coprime pairs over `R` define the
same point of `ℙ¹(K)` exactly when they differ by a unit of `R`. -/
theorem mk_algebraMap_comp_eq_mk_iff_of_isCoprime {R K : Type*} [CommSemiring R]
    [DivisionRing K] [Algebra R K] [FaithfulSMul R K] {y y' : Fin 2 → R}
    (hy : IsCoprime (y 0) (y 1)) (hy' : IsCoprime (y' 0) (y' 1)) :
    mk K (algebraMap R K ∘ y) hy.algebraMap_comp_ne_zero =
        mk K (algebraMap R K ∘ y') hy'.algebraMap_comp_ne_zero ↔
      ∃ u : Rˣ, u • y' = y :=
  mk_algebraMap_comp_eq_mk_iff_of_span_range_eq_top ((Ideal.span_range_fin_two_eq_top_iff y).2 hy)
    ((Ideal.span_range_fin_two_eq_top_iff y').2 hy')

/-- **Coprime representatives over a Bézout domain.** Every point of `ℙ¹(K)` is represented by the
image of a coprime pair over `R`: clear the denominators of a representative and divide by the gcd
of its coordinates. -/
theorem exists_isCoprime_mk_algebraMap_comp_eq (R : Type*) {K : Type*} [CommRing R] [IsBezout R]
    [Field K] [Algebra R K] [IsFractionRing R K] (P : ℙ K (Fin 2 → K)) :
    ∃ (y : Fin 2 → R) (hy : IsCoprime (y 0) (y 1)),
      mk K (algebraMap R K ∘ y) hy.algebraMap_comp_ne_zero = P := by
  classical
  have := IsDomain.of_faithfulSMul R K
  let := IsBezout.toGCDDomain R
  obtain ⟨z, -, rfl⟩ := exists_mk_algebraMap_comp_eq R P
  obtain ⟨a, b, ha, hb, hab⟩ := extract_gcd (z 0) (z 1)
  have hab : IsCoprime (![a, b] 0) (![a, b] 1) := by
    rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact (gcd_isUnit_iff a b).mp hab
  generalize gcd (z 0) (z 1) = g at ha hb
  refine ⟨![a, b], hab, ((mk_eq_mk_iff' ..).2 ⟨algebraMap R K g, funext fun i ↦ ?_⟩).symm⟩
  fin_cases i <;> simp [ha, hb]

open Matrix MulAction in
/-- **Orbits on points with coprime representatives.** Two points `[v]` and `[w]` of `ℙ¹(K)` with
coprime representatives over `R` lie in one orbit of the image of a subgroup `Γ` of `GL₂(R)`
exactly when some `γ ∈ Γ` carries `v` to a unit multiple of `w`, since coprime representatives are
unique up to a unit. -/
theorem orbitRel_map_mk_iff_of_isCoprime {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    [FaithfulSMul R K] (Γ : Subgroup (GL (Fin 2) R)) {v w : Fin 2 → R}
    (hv : IsCoprime (v 0) (v 1)) (hw : IsCoprime (w 0) (w 1)) :
    orbitRel (Γ.map (GeneralLinearGroup.map (algebraMap R K))) (ℙ K (Fin 2 → K))
        (mk K (algebraMap R K ∘ w) hw.algebraMap_comp_ne_zero)
        (mk K (algebraMap R K ∘ v) hv.algebraMap_comp_ne_zero) ↔
      ∃ γ ∈ Γ, ∃ t : Rˣ, γ • v = t • w := by
  rw [orbitRel_apply, mem_orbit_iff]
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨γ, hγ, hg⟩ := Subgroup.mem_map.mp g.property
    rw [Subgroup.smul_def, ← hg, smul_mk] at h
    simp only [← GeneralLinearGroup.comp_smul_eq_map_smul] at h
    obtain ⟨u, hu⟩ :=
      (mk_algebraMap_comp_eq_mk_iff_of_isCoprime (GeneralLinearGroup.isCoprime_smul γ hv) hw).1 h
    exact ⟨γ, hγ, u, hu.symm⟩
  · rintro ⟨γ, hγ, t, ht⟩
    refine ⟨⟨_, Subgroup.mem_map_of_mem _ hγ⟩, ?_⟩
    rw [Subgroup.mk_smul, smul_mk]
    simp only [← GeneralLinearGroup.comp_smul_eq_map_smul]
    exact (mk_algebraMap_comp_eq_mk_iff_of_isCoprime
      (GeneralLinearGroup.isCoprime_smul γ hv) hw).2 ⟨t, ht.symm⟩

end Projectivization
