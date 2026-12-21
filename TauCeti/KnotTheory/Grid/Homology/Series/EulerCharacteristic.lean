/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.EulerCharacteristic
public import TauCeti.KnotTheory.Grid.Homology.Series.FullyBlocked
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The Euler characteristics of `GH~` and of `G-hat`

For a grid diagram with an odd number of components, fully blocked grid homology `GH~` is bigraded
by (`O`-Maslov, Alexander) degrees, with Poincaré series
`TauCeti.OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries`, and its graded Euler
characteristic `TauCeti.OddComponentGridDiagram.gradedHomologyEulerChar` was computed degree by
degree from the homology of the Maslov-graded complexes
`TauCeti.OddComponentGridDiagram.gradedFullyBlockedComplex a`. This file identifies the two
descriptions, and deduces the relation between the Euler characteristics of `GH~` and of simply
blocked grid homology `G-hat` of a knot.

* **The graded complex computes the homogeneous pieces.** The homology of the graded complex in
  Alexander degree `a` and Maslov degree `m` is the bidegree-`(m, a)` piece of `GH~`
  (`TauCeti.OddComponentGridDiagram.gradedFullyBlockedComplexHomologyEquiv`): a cycle of bidegree
  `(m, a)` is a fully blocked cycle, every homogeneous class is the class of such a cycle, and a
  cycle of bidegree `(m, a)` that is a boundary is the boundary of the homogeneous part of
  bidegree `(m + 1, a)` of any of its primitives.
* **Euler–Poincaré.** Hence the Alexander-graded Euler characteristic `TauCeti.Bigraded.euler` of
  the Poincaré series of `GH~` is that of the grid chain module, the alternating count of grid
  states by Alexander degree
  (`TauCeti.OddComponentGridDiagram.euler_bigradedFullyBlockedHomologyPoincareSeries`).
* **Knots.** For a knot grid of size `n`, `GH~` is `G-hat ⊗ W ^ (n - 1)` as bigraded vector
  spaces, and `W` has Euler characteristic `1 - t⁻¹`. So the alternating count of grid states is
  `(1 - t⁻¹) ^ (n - 1) χ(G-hat)`
  (`TauCeti.GridDiagram.IsKnot.euler_bigradedPoincareSeries`), which is Ozsváth–Stipsicz–Szabó's
  `χ(GH~) = (1 - t⁻¹) ^ (n - 1) χ(G-hat)`
  (`TauCeti.GridDiagram.IsKnot.gradedHomologyEulerChar_eq`, written in the square root `T` of
  the Alexander variable `t = T ^ 2` used by the grid state sum and the grid determinant). With the
  grid determinant formula, `(1 - t⁻¹) ^ (n - 1) χ(G-hat)` is the normalized determinant of the
  weight matrix of the grid
  (`IsKnot.one_sub_T_pow_mul_gradedSimplyBlockedHomologyEulerChar_eq_smul_T_mul_det_weightMatrix`),
  and since `ℤ[t, t⁻¹]` has no zero divisors, `χ(GH~)` determines `χ(G-hat)`
  (`IsKnot.gradedSimplyBlockedHomologyEulerChar_eq_of_gradedHomologyEulerChar_eq`).

That the grid determinant, and so `χ(G-hat)`, is the symmetrized Alexander polynomial of the knot
presented by the grid is not proved here.

## Main definitions

* `TauCeti.OddComponentGridDiagram.gradedFullyBlockedComplexHomologyEquiv`: the homology of the
  graded fully blocked complex is a homogeneous piece of `GH~`.

## Main results

* `TauCeti.OddComponentGridDiagram.euler_bigradedFullyBlockedHomologyPoincareSeries`: the
  Euler–Poincaré identity for the Poincaré series of `GH~`.
* `TauCeti.GridDiagram.IsKnot.euler_bigradedPoincareSeries`: the alternating count of the grid
  states of a knot grid of size `n` is `(1 - t⁻¹) ^ (n - 1) χ(G-hat)`.
* `TauCeti.GridDiagram.IsKnot.gradedHomologyEulerChar_eq`: `χ(GH~) = (1 - t⁻¹) ^ (n - 1) χ(G-hat)`.

## References

Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and Links*, Section 4.7 (the graded Euler
characteristics of `GH~` and of `G-hat`, and the factor `(1 - t⁻¹) ^ (n - 1)` relating them).
-/

public section

open CategoryTheory LaurentPolynomial

namespace TauCeti.OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n)

local notation "F" => ZMod 2

/-- A chain of the graded complex in Maslov degree `m`, as a grid chain. -/
private noncomputable def gradedFullyBlockedComplexInclusion (a m : ℤ) :
    (G.gradedFullyBlockedComplex a).X m →ₗ[F] GridChain F n :=
  G.bigradedChainInclusion F (m, a) ∘ₗ (eqToHom (G.gradedFullyBlockedComplex_X a m)).hom

private theorem gradedFullyBlockedComplexInclusion_injective (a m : ℤ) :
    Function.Injective (G.gradedFullyBlockedComplexInclusion a m) :=
  (G.bigradedChainInclusion_injective F (m, a)).comp
    (Function.LeftInverse.injective (g := (eqToHom (G.gradedFullyBlockedComplex_X a m).symm).hom)
      (eqToIso (G.gradedFullyBlockedComplex_X a m)).hom_inv_id_apply)

/-- The inclusion of the graded complex cancels the identification of a homogeneous grid chain
with a chain of the graded complex. -/
private theorem gradedFullyBlockedComplexInclusion_eqToHom_symm (a m : ℤ)
    (c : G.BigradedChainPiece F (m, a)) :
    G.gradedFullyBlockedComplexInclusion a m
        ((eqToHom (G.gradedFullyBlockedComplex_X a m).symm).hom c) =
      G.bigradedChainInclusion F (m, a) c := by
  rw [gradedFullyBlockedComplexInclusion, LinearMap.comp_apply, ← ModuleCat.comp_apply,
    eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]

/-- The inclusion of the graded complex intertwines its differential with the fully blocked
differential. -/
private theorem gradedFullyBlockedComplexInclusion_d (a : ℤ) {i j : ℤ} (hij : j + 1 = i)
    (x : (G.gradedFullyBlockedComplex a).X i) :
    G.gradedFullyBlockedComplexInclusion a j (((G.gradedFullyBlockedComplex a).d i j).hom x) =
      G.val.fullyBlockedDifferential (G.gradedFullyBlockedComplexInclusion a i x) := by
  subst hij
  rw [gradedFullyBlockedComplex_d]
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    gradedFullyBlockedComplexInclusion_eqToHom_symm, ModuleCat.hom_ofHom,
    bigradedChainInclusion_gradedFullyBlockedDifferential, gradedFullyBlockedComplexInclusion,
    LinearMap.comp_apply]

/-- A cycle of the graded complex is a fully blocked cycle. -/
private theorem gradedFullyBlockedComplexInclusion_mem_fullyBlockedCycles (a m : ℤ)
    (z : LinearMap.ker ((G.gradedFullyBlockedComplex a).d m (m - 1)).hom) :
    G.gradedFullyBlockedComplexInclusion a m z ∈ G.val.fullyBlockedCycles := by
  rw [GridDiagram.mem_fullyBlockedCycles,
    ← G.gradedFullyBlockedComplexInclusion_d a (sub_add_cancel m 1),
    LinearMap.mem_ker.1 z.property, map_zero]

/-- The class in fully blocked homology of a cycle of the graded complex in bidegree `(m, a)`. -/
private noncomputable def gradedFullyBlockedComplexHomologyClass (a m : ℤ) :
    LinearMap.ker ((G.gradedFullyBlockedComplex a).d m (m - 1)).hom →ₗ[F]
      G.bigradedFullyBlockedHomologyPiece (m, a) :=
  LinearMap.codRestrict _
    (G.val.fullyBlockedBoundariesInCycles.mkQ ∘ₗ
      LinearMap.codRestrict G.val.fullyBlockedCycles
        (G.gradedFullyBlockedComplexInclusion a m ∘ₗ Submodule.subtype _)
        (G.gradedFullyBlockedComplexInclusion_mem_fullyBlockedCycles a m))
    fun _ ↦ G.mem_bigradedFullyBlockedHomologyPiece_iff_exists.2 ⟨_, ⟨_, rfl⟩, rfl⟩

private theorem coe_gradedFullyBlockedComplexHomologyClass (a m : ℤ)
    (z : LinearMap.ker ((G.gradedFullyBlockedComplex a).d m (m - 1)).hom) :
    (G.gradedFullyBlockedComplexHomologyClass a m z : G.val.fullyBlockedHomology) =
      Submodule.Quotient.mk ⟨G.gradedFullyBlockedComplexInclusion a m z,
        G.gradedFullyBlockedComplexInclusion_mem_fullyBlockedCycles a m z⟩ :=
  rfl

private theorem gradedFullyBlockedComplexHomologyClass_surjective (a m : ℤ) :
    Function.Surjective (G.gradedFullyBlockedComplexHomologyClass a m) := by
  rintro ⟨y, hy⟩
  obtain ⟨z, ⟨c, hc⟩, rfl⟩ := G.mem_bigradedFullyBlockedHomologyPiece_iff_exists.1 hy
  set x := (eqToHom (G.gradedFullyBlockedComplex_X a m).symm).hom c
  have hx : G.gradedFullyBlockedComplexInclusion a m x = z := by
    rw [gradedFullyBlockedComplexInclusion_eqToHom_symm, hc]
  have hxker : x ∈ LinearMap.ker ((G.gradedFullyBlockedComplex a).d m (m - 1)).hom := by
    refine LinearMap.mem_ker.2 (G.gradedFullyBlockedComplexInclusion_injective a (m - 1) ?_)
    rw [G.gradedFullyBlockedComplexInclusion_d a (sub_add_cancel m 1), hx, map_zero,
      ← GridDiagram.mem_fullyBlockedCycles]
    exact z.property
  refine ⟨⟨x, hxker⟩, Subtype.ext ?_⟩
  rw [coe_gradedFullyBlockedComplexHomologyClass]
  congr 1
  exact Subtype.ext hx

private theorem gradedFullyBlockedComplexHomologyClass_eq_zero_iff (a m : ℤ)
    (z : LinearMap.ker ((G.gradedFullyBlockedComplex a).d m (m - 1)).hom) :
    G.gradedFullyBlockedComplexHomologyClass a m z = 0 ↔
      (z : (G.gradedFullyBlockedComplex a).X m) ∈
        LinearMap.range ((G.gradedFullyBlockedComplex a).d (m + 1) m).hom := by
  rw [← Submodule.coe_eq_zero, coe_gradedFullyBlockedComplexHomologyClass,
    GridDiagram.fullyBlockedHomology_mk_eq_zero_iff, GridDiagram.mem_fullyBlockedBoundaries]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨(eqToHom (G.gradedFullyBlockedComplex_X a (m + 1)).symm).hom
      (G.bigradedChainProjection F (m + 1, a) b),
      G.gradedFullyBlockedComplexInclusion_injective a m ?_⟩
    have hg : ((m + 1, a) - (1, 0) : ℤ × ℤ) = (m, a) := by ext <;> simp
    have h := G.fullyBlockedDifferential_bigradedChainInclusion_bigradedChainProjection (m + 1, a) b
    rw [hg, hb] at h
    rw [G.gradedFullyBlockedComplexInclusion_d a rfl,
      gradedFullyBlockedComplexInclusion_eqToHom_symm]
    simpa only [gradedFullyBlockedComplexInclusion, LinearMap.comp_apply,
      bigradedChainProjection_bigradedChainInclusion] using h
  · rintro ⟨w, hw⟩
    exact ⟨G.gradedFullyBlockedComplexInclusion a (m + 1) w, by
      rw [← G.gradedFullyBlockedComplexInclusion_d a rfl, hw]⟩

/-- **The homology of the graded fully blocked complex is a homogeneous piece of `GH~`.** In
Alexander degree `a`, the homology of the Maslov-graded fully blocked complex in degree `m` is the
bidegree-`(m, a)` piece of fully blocked grid homology: a cycle of bidegree `(m, a)` goes to its
class (`TauCeti.OddComponentGridDiagram.coe_gradedFullyBlockedComplexHomologyEquiv`). -/
noncomputable def gradedFullyBlockedComplexHomologyEquiv (a m : ℤ) :
    (G.gradedFullyBlockedComplex a).homology m ≃ₗ[F] G.bigradedFullyBlockedHomologyPiece (m, a) :=
  (G.gradedFullyBlockedComplex a).homologyLinearEquivOfSurjective (by simp) (p := m + 1)
    (by simp) (G.gradedFullyBlockedComplexHomologyClass a m)
    (G.gradedFullyBlockedComplexHomologyClass_surjective a m)
    (G.gradedFullyBlockedComplexHomologyClass_eq_zero_iff a m)

/-- The identification of the homology of the graded complex with a homogeneous piece of `GH~`
sends the class of a cycle `z` of the graded complex to the fully blocked homology class of `z`,
viewed as a grid chain of bidegree `(m, a)`. -/
theorem coe_gradedFullyBlockedComplexHomologyEquiv (a m : ℤ)
    (z : LinearMap.ker ((G.gradedFullyBlockedComplex a).d m (m - 1)).hom)
    (c : G.val.fullyBlockedCycles) (hc : (c : GridChain F n) =
      G.bigradedChainInclusion F (m, a) ((eqToHom (G.gradedFullyBlockedComplex_X a m)).hom z)) :
    (G.gradedFullyBlockedComplexHomologyEquiv a m
        ((G.gradedFullyBlockedComplex a).moduleCatKerHomologyClass (by simp) z) :
        G.val.fullyBlockedHomology) = Submodule.Quotient.mk c := by
  rw [gradedFullyBlockedComplexHomologyEquiv,
    HomologicalComplex.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass,
    coe_gradedFullyBlockedComplexHomologyClass]
  exact congrArg _ (Subtype.ext hc.symm)

/-- The homology of the graded fully blocked complex in Alexander degree `a` and Maslov degree
`m` has the dimension of the bidegree-`(m, a)` piece of `GH~`. -/
theorem finrank_homology_gradedFullyBlockedComplex (a m : ℤ) :
    Module.finrank F ((G.gradedFullyBlockedComplex a).homology m) =
      Module.finrank F (G.bigradedFullyBlockedHomologyPiece (m, a)) :=
  (G.gradedFullyBlockedComplexHomologyEquiv a m).finrank_eq

/-! ### The Euler characteristic of `GH~` -/

/-- **Euler–Poincaré for `GH~`.** The Alexander-graded Euler characteristic of fully blocked grid
homology is that of the grid chain module: in each Alexander degree, the alternating sum of the
dimensions of the homology equals the alternating count of the grid states. -/
theorem euler_bigradedFullyBlockedHomologyPoincareSeries :
    Bigraded.euler G.bigradedFullyBlockedHomologyPoincareSeries =
      Bigraded.euler (G.bigradedPoincareSeries F) := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun a ↦ ?_)
  rw [coeff_euler_bigradedPoincareSeries, ← alexanderHomologyEulerChar_eq_alexanderEulerChar,
    alexanderHomologyEulerChar_eq_finsum_finrank, Bigraded.coeff_euler_eq_finsum]
  simp_rw [coeff_bigradedFullyBlockedHomologyPoincareSeries,
    finrank_homology_gradedFullyBlockedComplex]

/-- The graded Euler characteristic of `GH~`, in the square root `T` of the Alexander variable, is
its Alexander-graded Euler characteristic after the substitution `T ↦ T ^ 2`. -/
theorem gradedHomologyEulerChar_eq_mapDomainAlgHom :
    G.gradedHomologyEulerChar = AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (2 : ℤ))
      (Bigraded.euler G.bigradedFullyBlockedHomologyPoincareSeries) := by
  rw [gradedHomologyEulerChar_eq_gradedEulerChar, gradedEulerChar_eq_mapDomainAlgHom,
    euler_bigradedFullyBlockedHomologyPoincareSeries]

end TauCeti.OddComponentGridDiagram

/-! ### Knot grids -/

namespace TauCeti.GridDiagram.IsKnot

open OddComponentGridDiagram

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)

local notation "F" => ZMod 2

/-- **The grid state count of a knot is `(1 - t⁻¹) ^ (n - 1)` times the Euler characteristic of
`G-hat`.** For a knot grid of size `n` and any blocked column `i`, the Alexander-graded Euler
characteristic of the grid chain module, the alternating count of grid states by Alexander degree,
is `(1 - T⁻¹) ^ (n - 1)` times the Alexander-graded Euler characteristic of simply blocked grid
homology `G-hat`. -/
theorem euler_bigradedPoincareSeries (i : Fin n) :
    Bigraded.euler (hG.toOddComponentGridDiagram.bigradedPoincareSeries F) =
      (1 - T (-1)) ^ (n - 1) * hG.gradedSimplyBlockedHomologyEulerChar F i := by
  rw [← euler_bigradedFullyBlockedHomologyPoincareSeries,
    hG.bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow i, Bigraded.euler_mul_W_pow,
    gradedSimplyBlockedHomologyEulerChar_eq_euler, mul_comm]

/-- **`χ(GH~) = (1 - t⁻¹) ^ (n - 1) χ(G-hat)` for knots.** For a knot grid of size `n` and any
blocked column `i`, the graded Euler characteristic of fully blocked grid homology, written in the
square root `T` of the Alexander variable `t = T ^ 2`, is `(1 - T⁻²) ^ (n - 1)` times the
Alexander-graded Euler characteristic of `G-hat` with `T ^ 2` substituted for `T`. -/
theorem gradedHomologyEulerChar_eq (i : Fin n) :
    hG.toOddComponentGridDiagram.gradedHomologyEulerChar =
      (1 - T (-2)) ^ (n - 1) * AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ
        (AddMonoidHom.mulRight (2 : ℤ)) (hG.gradedSimplyBlockedHomologyEulerChar F i) := by
  rw [gradedHomologyEulerChar_eq_mapDomainAlgHom, euler_bigradedFullyBlockedHomologyPoincareSeries,
    hG.euler_bigradedPoincareSeries i, map_mul, map_pow, map_sub, map_one,
    LaurentPolynomial.mapDomainAlgHom_mulRight_T]
  norm_num

/-- **The Euler characteristic of `G-hat` and the grid determinant.** For a knot grid of size `n`
and any blocked column `i`, `(1 - T⁻²) ^ (n - 1)` times the Alexander-graded Euler characteristic
of `G-hat`, with `T ^ 2` substituted for `T`, is the normalized determinant of the weight matrix
of the grid. -/
theorem one_sub_T_pow_mul_gradedSimplyBlockedHomologyEulerChar_eq_smul_T_mul_det_weightMatrix
    (i : Fin n) :
    (1 - T (-2)) ^ (n - 1) * AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ
        (AddMonoidHom.mulRight (2 : ℤ)) (hG.gradedSimplyBlockedHomologyEulerChar F i) =
      (Equiv.Perm.sign G.O.toPerm * ((n : ℤ) + 1).negOnePow) •
        (T G.alexanderTwoShift * G.weightMatrix.det) := by
  rw [← hG.gradedHomologyEulerChar_eq i, gradedHomologyEulerChar_eq_smul_T_mul_det_weightMatrix]

/-- **`χ(GH~)` determines `χ(G-hat)`.** If the graded Euler characteristic of fully blocked grid
homology of a knot grid of size `n` is `(1 - T⁻²) ^ (n - 1)` times `p` with `T ^ 2` substituted
for `T`, then the Alexander-graded Euler characteristic of `G-hat` is `p`. -/
theorem gradedSimplyBlockedHomologyEulerChar_eq_of_gradedHomologyEulerChar_eq (i : Fin n)
    {p : ℤ[T;T⁻¹]}
    (h : hG.toOddComponentGridDiagram.gradedHomologyEulerChar =
      (1 - T (-2)) ^ (n - 1) * AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ
        (AddMonoidHom.mulRight (2 : ℤ)) p) :
    hG.gradedSimplyBlockedHomologyEulerChar F i = p := by
  rw [hG.gradedHomologyEulerChar_eq i] at h
  have hne : (1 - T (-2) : ℤ[T;T⁻¹]) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (by rw [← T_zero]; exact T_sub_T_ne_zero (by norm_num))
  exact AddMonoidAlgebra.mapDomain_injective (mul_left_injective₀ (two_ne_zero : (2 : ℤ) ≠ 0))
    (mul_left_cancel₀ hne h)

end TauCeti.GridDiagram.IsKnot
