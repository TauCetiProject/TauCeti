/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint

/-!
# Values and powers of central cocharacters

A cocharacter that is central at its universal Laurent polynomial point has central
values over every value algebra. A nonzero power of a cocharacter is central exactly
when the original cocharacter is central. Both facts hold for bialgebras.
-/

public noncomputable section

open WithConv

namespace TauCeti.Cocharacter

variable {R H : Type*} [CommRing R]

section Bialgebra

variable [Ring H] [_root_.Bialgebra R H] {a : H →ₐc[R] LaurentPolynomial R}

/-- Values of a central cocharacter stay central under every change of value algebra. -/
theorem _root_.TauCeti.HopfAlgebra.IsCentralPoint.pointsHom
    (ha : HopfAlgebra.IsCentralPoint (toConv a.toAlgHom))
    {A : Type*} [CommRing A] [Algebra R A] (u : Aˣ) :
    HopfAlgebra.IsCentralPoint (pointsHom A a u) := by
  rw [pointsHom_apply, BialgHom.mapDomain_toConv]
  exact ha.mapValue _

/-- Powers of a central cocharacter are central, including the zeroth power. -/
theorem _root_.TauCeti.HopfAlgebra.IsCentralPoint.powCocharacter
    (ha : HopfAlgebra.IsCentralPoint (toConv a.toAlgHom)) (n : ℤ) :
    HopfAlgebra.IsCentralPoint (toConv (a.powCocharacter n).toAlgHom) := by
  rw [← (a.powCocharacter n).genericPoint_self, genericPoint_eq_pointsHom,
    BialgHom.pointsHom_powCocharacter]
  exact ha.pointsHom _

/-- A nonzero power detects centrality. Substitution by `Tⁿ` is injective on
Laurent polynomials, even over rings with zero divisors. -/
@[simp]
theorem isCentralPoint_powCocharacter_iff {n : ℤ} (hn : n ≠ 0) :
    HopfAlgebra.IsCentralPoint (toConv (a.powCocharacter n).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (toConv a.toAlgHom) := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ha.powCocharacter n⟩
  rw [HopfAlgebra.isCentralPoint_def]
  intro A _ _ f g
  -- Over A[T,T⁻¹] test commutation after the injective substitution T ↦ Tⁿ.
  let ψ : LaurentPolynomial A →ₐ[R] LaurentPolynomial A :=
    AddMonoidAlgebra.mapDomainAlgHom R A (AddMonoidHom.mulRight n)
  have hψ : Function.Injective ψ := LaurentPolynomial.mapDomainAlgHom_mulRight_injective hn
  have hu : Units.map ψ.toMonoidHom (LaurentPolynomial.genericUnit A) =
      LaurentPolynomial.genericUnit A ^ n := by
    apply Units.ext
    simp only [Units.coe_map, LaurentPolynomial.genericUnit_val,
      LaurentPolynomial.genericUnit_zpow_val, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ψ,
      LaurentPolynomial.mapDomainAlgHom_mulRight_T, one_mul]
  have hc : Commute (genericPoint A a) (constPoint A g) := by
    refine (commute_map_iff (AlgHom.mapValue_injective (H := H) hψ)).mp ?_
    rw [genericPoint_eq_pointsHom, mapValue_pointsHom, hu, ← BialgHom.pointsHom_powCocharacter]
    exact (h.pointsHom _).commute _
  -- Evaluate T at its image under f to recover the original pair of points.
  let u := Units.map f.toMonoidHom (LaurentPolynomial.genericUnit R)
  rw [← a.genericPoint_self, genericPoint_eq_pointsHom, mapValue_pointsHom]
  simpa only [BialgHom.mapValue_laurentEval_genericPoint, mapValue_laurentEval_constPoint] using
    hc.map (AlgHom.mapValue ((laurentEval (R := A) u).restrictScalars R))

@[simp]
theorem isCentralPoint_oppositeCocharacter_iff :
    HopfAlgebra.IsCentralPoint (toConv a.oppositeCocharacter.toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (toConv a.toAlgHom) := by
  rw [← BialgHom.powCocharacter_neg_one, isCentralPoint_powCocharacter_iff (by decide)]

end Bialgebra

section Hopf

variable [Ring H] [_root_.HopfAlgebra R H] {a : H →ₐc[R] LaurentPolynomial R}

/-- A central cocharacter takes central values over every value algebra. -/
theorem _root_.TauCeti.HopfAlgebra.IsCentralPoint.pointsHom_mem_center
    (ha : HopfAlgebra.IsCentralPoint (toConv a.toAlgHom)) {A : Type*} [CommRing A] [Algebra R A]
    (u : Aˣ) : pointsHom A a u ∈ Subgroup.center (WithConv (H →ₐ[R] A)) :=
  HopfAlgebra.center_le_center (HopfAlgebra.mem_center.mpr (ha.pointsHom u))

end Hopf

end TauCeti.Cocharacter
