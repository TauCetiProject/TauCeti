/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Basic
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Fan
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.RayIdeal
public import TauCeti.Geometry.Toric.Algebraic.Fan.Ray
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# Invariant prime divisors of toric schemes

Let `Φ` be a finite fan and `R` a Noetherian domain, for instance a field. Each ray `ρ` of `Φ`
gives a prime divisor `D_ρ` of the toric scheme `X_{Φ,R}`: the closure of the codimension-one
torus orbit of `ρ`. Its generic point lies in the affine chart `Spec R[P_ρ]` of the cone of the
ray, where it is the ray ideal, spanned by the monomials `χ ^ m` with `m(v_ρ) > 0` for the
primitive generator `v_ρ`; this ideal is principal, prime and of height one
(`TauCeti.Toric.rayChartPoint`), so its image in `X_{Φ,R}` is a codimension-one point.

The generic point of `D_ρ` lies in the affine chart of a cone `σ` of `Φ` exactly when `ρ` is a ray
of `σ`, and there it is the ray ideal of `ρ` in `R[P_σ]`. In particular it lies outside the dense
torus, and distinct rays give distinct generic points. Conversely, every codimension-one point
outside the dense torus is the generic point of some `D_ρ`: in the chart of a cone, a prime
containing a monomial contains the ideal of a ray of that cone. So the `D_ρ` are exactly the prime
divisors of `X_{Φ,R}` contained in the complement of the torus.

Hence the map sending integer ray coefficients `a` to the Weil divisor `∑_ρ a_ρ D_ρ` is an
injective homomorphism from `ℤ ^ Σ(1)` to the group of Weil divisors of `X_{Φ,R}`: the coefficient
of `∑_ρ a_ρ D_ρ` at `D_ρ` is `a_ρ`, and its coefficient at every other codimension-one point is
zero. Its image consists of the Weil divisors with no component meeting the dense torus. No
regularity of the cones is needed. The coefficients are kept with their multiplicities;
`2 D_ρ` and `D_ρ` are different Weil divisors.

## Main declarations

* `TauCeti.Toric.Fan.rayGenericPoint`: the generic point of the invariant prime divisor `D_ρ`, as
  a codimension-one point of `X_{Φ,R}`.
* `TauCeti.Toric.Fan.coe_rayGenericPoint_eq_affineChartι`: in the chart of a cone containing `ρ`,
  it is the ray ideal, and `TauCeti.Toric.Fan.coe_rayGenericPoint_eq_rayChartPoint` specializes
  this to the chart of `ρ`.
* `TauCeti.Toric.Fan.comap_affineChartι_vanishingIdeal_rayGenericPoint_of_le`,
  `TauCeti.Toric.Fan.comap_affineChartι_vanishingIdeal_rayGenericPoint_of_not_le`, and
  `TauCeti.Toric.Fan.comap_vanishingIdeal_rayGenericPoint`: chart restriction and base-change
  pullback of the vanishing ideal sheaf of `D_ρ`.
* `TauCeti.Toric.Fan.rayGenericPoint_mem_range_affineChartι_iff`: it lies in the chart of `σ`
  exactly when `ρ` is a ray of `σ`.
* `TauCeti.Toric.Fan.rayGenericPoint_injective`: distinct rays give distinct prime divisors.
* `TauCeti.Toric.Fan.range_rayGenericPoint`: the generic points of the `D_ρ` are exactly the
  codimension-one points outside the dense torus.
* `TauCeti.Toric.Fan.invariantWeilDivisor`: the homomorphism `a ↦ ∑_ρ a_ρ D_ρ` from integer ray
  coefficients to Weil divisors, with `TauCeti.Toric.Fan.invariantWeilDivisor_apply_rayGenericPoint`
  and `TauCeti.Toric.Fan.invariantWeilDivisor_injective`.
* `TauCeti.Toric.Fan.mem_range_invariantWeilDivisor_iff`: a Weil divisor is an integer combination
  of the `D_ρ` exactly when its coefficients vanish at the codimension-one points of the dense
  torus.

## References

* W. Fulton, *Introduction to Toric Varieties*, §3.3.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §4.1.
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §8, Definition/Proposition 8.4.

The construction follows `QPainleve/Geometry/Toric/Fan/Boundary/Ray/GenericPoint.lean` in the
QPainleve project (https://github.com/q-painleve-lean/QPainleve, Apache-2.0), where it is carried
out for regular fans; here the cones may be singular.
-/

public section

open AlgebraicGeometry AddMonoidAlgebra TauCeti.AlgebraicGeometry
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} {Φ : Fan i}

/-! ### The generic points of the invariant prime divisors -/

/-- Every monomial of the chart of a ray becomes a unit on the chart of a face of the ray not
containing its primitive generator, since such a face is the zero cone. -/
private theorem isUnit_faceAffineChartRingMap_single_of_notMem {ρ : Φ.Ray}
    {τ : PointedCone ℝ V} (hτ : τ.IsFaceOf ρ.toCone.val) (hv : i ρ.primitiveGenerator ∉ τ)
    (a : dualSemigroup Φ.lattice ρ.toCone.val) :
    IsUnit (faceAffineChartRingMap R Φ.lattice hτ (single a 1)) := by
  have hρ := Ray.toCone_eq_hull_primitiveGenerator ρ
  -- Every point of `τ` is a nonnegative multiple of `v`, and a positive multiple would put `v`
  -- in `τ`; so `τ` is the zero cone and every character is nonnegative on it.
  have hneg : -a.val ∈ dualSemigroup Φ.lattice τ := by
    rw [mem_dualSemigroup]
    intro x hx
    obtain ⟨t, ht, rfl⟩ := PointedCone.mem_hull_singleton.mp (hρ ▸ hτ.le hx)
    rcases ht.lt_or_eq with ht | rfl
    · refine absurd ?_ hv
      simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using τ.smul_mem (inv_nonneg.mpr ht.le) hx
    · simp
  refine IsUnit.of_mul_eq_one (single ⟨-a.val, hneg⟩ 1) ?_
  rw [faceAffineChartRingMap_single, single_mul_single, mul_one, AddMonoidAlgebra.one_def]
  congr 1
  exact Subtype.ext (by simp)

section GenericPoint

variable [IsDomain R] [IsNoetherianRing R]

/-- The generic point of the invariant prime divisor `D_ρ` of a ray `ρ` of a finite fan, over a
Noetherian domain: the image in the toric scheme of the ray ideal of the chart of the ray, as a
codimension-one point. -/
noncomputable def rayGenericPoint (ρ : Φ.Ray) : CodimensionOnePoint (Φ.finiteFanScheme R) :=
  CodimensionOnePoint.mapOfIsOpenImmersion (Φ.affineChartι R ρ.toCone)
    (rayChartPoint Φ.lattice (Φ.isToricCone ρ.toCone.property) R
      (Ray.toPointedCone_toToricRay Φ ρ ρ.toCone le_rfl))

/-- In the affine chart of a cone `σ` containing the ray `ρ`, the generic point of the invariant
prime divisor `D_ρ` is the ray ideal of `ρ` in `R[P_σ]`. -/
theorem coe_rayGenericPoint_eq_affineChartι (ρ : Φ.Ray) (σ : Φ.cones) (h : ρ.toCone ≤ σ) :
    (Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R) = Φ.affineChartι R σ
      ⟨rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R (ρ.toToricRay Φ σ h),
        inferInstance⟩ := by
  have hface := Φ.isFaceOf_of_le σ.property ρ.toCone.property h
  rw [rayGenericPoint, CodimensionOnePoint.coe_mapOfIsOpenImmersion,
    ← Φ.faceAffineChartMap_comp_affineChartι R hface, Scheme.Hom.comp_apply]
  congr 1
  apply PrimeSpectrum.ext
  rw [faceAffineChartMap_def, Spec.map_apply]
  refine (PrimeSpectrum.comap_asIdeal (faceAffineChartRingMap R Φ.lattice hface).toRingHom _).trans
    ?_
  rw [rayChartPoint_asIdeal]
  refine (comap_faceAffineChartRingMap_rayChartIdeal Φ.lattice
    (Φ.isToricCone σ.property) R hface _).trans ?_
  congr 1
  exact ToricRay.toPointedCone_injective ((ToricRay.toPointedCone_faceEmbedding hface _).trans
    ((Ray.toPointedCone_toToricRay Φ ρ _ _).trans (Ray.toPointedCone_toToricRay Φ ρ σ h).symm))

/-- In the affine chart of the ray `ρ` itself, the generic point of the invariant prime divisor
`D_ρ` is `rayChartPoint`. -/
theorem coe_rayGenericPoint_eq_rayChartPoint (ρ : Φ.Ray) :
    (Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R) =
      Φ.affineChartι R ρ.toCone
        (rayChartPoint Φ.lattice (Φ.isToricCone ρ.toCone.property) R
          (Ray.toPointedCone_toToricRay Φ ρ ρ.toCone le_rfl)).val :=
  CodimensionOnePoint.coe_mapOfIsOpenImmersion _ _

/-- The generic point of the invariant prime divisor `D_ρ` lies in the affine chart of a cone `σ`
exactly when `ρ` is a ray of `σ`. -/
theorem rayGenericPoint_mem_range_affineChartι_iff (ρ : Φ.Ray) (σ : Φ.cones) :
    (Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R) ∈ Set.range (Φ.affineChartι R σ) ↔
      ρ.toCone ≤ σ := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun h ↦ ⟨_, (Φ.coe_rayGenericPoint_eq_affineChartι R ρ σ h).symm⟩⟩
  rw [rayGenericPoint, CodimensionOnePoint.coe_mapOfIsOpenImmersion, eq_comm,
    affineChartι_apply_eq_affineChartι_apply_iff] at hy
  obtain ⟨z, hz, -⟩ := hy
  by_contra hle
  have hτ := Φ.inf_isFaceOf_left ρ.toCone.property σ.property
  -- The generator `v` of `ρ` is not in `σ`, so it is not in the face `ρ ⊓ σ` of `ρ`.
  have hv : i ρ.primitiveGenerator ∉ ρ.toCone.val ⊓ σ.val := fun hv ↦ hle <| by
    refine Subtype.coe_le_coe.mp ?_
    rw [Ray.toCone_eq_hull_primitiveGenerator ρ]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (inf_le_right (a := ρ.toCone.val) hv))
  obtain ⟨a, ha⟩ := exists_apply_primitiveGenerator_eq_one Φ.lattice
    (Φ.isToricCone ρ.toCone.property) (Ray.toPointedCone_toToricRay Φ ρ ρ.toCone le_rfl)
  rw [Ray.primitiveGenerator_toToricRay] at ha
  -- The monomial `χ ^ a` lies in the ray ideal, but it is a unit on the chart of `ρ ⊓ σ`.
  have hmem : single a (1 : R) ∈ rayChartIdeal Φ.lattice (Φ.isToricCone ρ.toCone.property) R
      (ρ.toToricRay Φ ρ.toCone le_rfl) := by
    rw [single_mem_rayChartIdeal_iff, Ray.primitiveGenerator_toToricRay, ha]
    exact Or.inr one_pos
  rw [← rayChartPoint_asIdeal Φ.lattice (Φ.isToricCone ρ.toCone.property) R
    (Ray.toPointedCone_toToricRay Φ ρ ρ.toCone le_rfl), ← hz, faceAffineChartMap_def,
    Spec.map_apply] at hmem
  exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_comap.mp ((PrimeSpectrum.comap_asIdeal _ z).le hmem))
    (isUnit_faceAffineChartRingMap_single_of_notMem R hτ hv a))

/-- The generic point of an invariant prime divisor lies outside the dense torus, the chart of
the zero cone. -/
theorem rayGenericPoint_notMem_range_affineChartι_bot (ρ : Φ.Ray)
    (h₀ : (⊥ : PointedCone ℝ V) ∈ Φ.cones) :
    (Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R) ∉ Set.range (Φ.affineChartι R ⟨⊥, h₀⟩) := by
  rw [rayGenericPoint_mem_range_affineChartι_iff]
  exact fun h ↦ Ray.toCone_ne_bot Φ ρ (le_bot_iff.mp (Subtype.coe_le_coe.mpr h))

/-- Distinct rays of a fan give distinct invariant prime divisors. -/
theorem rayGenericPoint_injective : Function.Injective (Φ.rayGenericPoint R) := by
  intro ρ ρ' h
  have h₁ := (Φ.rayGenericPoint_mem_range_affineChartι_iff R ρ ρ'.toCone).mp
    (h ▸ (Φ.rayGenericPoint_mem_range_affineChartι_iff R ρ' ρ'.toCone).mpr le_rfl)
  have h₂ := (Φ.rayGenericPoint_mem_range_affineChartι_iff R ρ' ρ.toCone).mp
    (h ▸ (Φ.rayGenericPoint_mem_range_affineChartι_iff R ρ ρ.toCone).mpr le_rfl)
  exact Subtype.ext (le_antisymm h₁ h₂)

/-- Two rays have the same invariant prime divisor exactly when they are equal. -/
@[simp]
theorem rayGenericPoint_inj {ρ ρ' : Φ.Ray} :
    Φ.rayGenericPoint R ρ = Φ.rayGenericPoint R ρ' ↔ ρ = ρ' :=
  (Φ.rayGenericPoint_injective R).eq_iff

/-- Every codimension-one point of the toric scheme outside the dense torus is the generic point of
an invariant prime divisor. -/
theorem exists_rayGenericPoint_eq_of_notMem_range_affineChartι_bot
    (h₀ : (⊥ : PointedCone ℝ V) ∈ Φ.cones) (x : CodimensionOnePoint (Φ.finiteFanScheme R))
    (hx : (x : Φ.finiteFanScheme R) ∉ Set.range (Φ.affineChartι R ⟨⊥, h₀⟩)) :
    ∃ ρ : Φ.Ray, Φ.rayGenericPoint R ρ = x := by
  -- The point lies in the chart of some cone `σ`, where its prime contains the monomial whose
  -- localization is the torus. It then contains the ideal of a ray of `σ`, so it specializes
  -- the generic point of that ray's divisor, and two codimension-one points so related coincide.
  obtain ⟨σ, y, hy⟩ := Φ.exists_affineChartι_apply_eq R x.val
  have hσ := Φ.isToricCone σ.property
  have hface : (⊥ : PointedCone ℝ V).IsFaceOf σ.val := hσ.salient.bot_isFaceOf
  obtain ⟨m, hm, heq⟩ := hσ.rational.exists_mem_dualSemigroup_inf_ker_eq Φ.lattice hface
  let χ : dualSemigroup Φ.lattice σ := ⟨m, hm⟩
  have hτ := PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup Φ.lattice m).mp hm)
  have hbot : (⟨_, Φ.mem_of_isFaceOf σ.property hτ⟩ : Φ.cones) = ⟨⊥, h₀⟩ := Subtype.ext heq
  -- The prime of `y` contains the monomial, since otherwise `y` comes from the torus chart.
  have hmy : single χ (1 : R) ∈ y.asIdeal := by
    by_contra hmy
    have hy' : y ∈ Set.range (faceAffineChartMap R Φ.lattice hτ) := by
      rw [range_faceAffineChartMap R Φ.lattice hσ.fg hτ χ rfl]
      exact (PrimeSpectrum.mem_basicOpen _ _).mpr hmy
    obtain ⟨z, rfl⟩ := hy'
    apply hx
    rw [← hbot]
    exact ⟨z, by rw [← hy, ← Φ.faceAffineChartMap_comp_affineChartι R hτ, Scheme.Hom.comp_apply]⟩
  have := y.isPrime
  obtain ⟨r, hr⟩ := exists_rayChartIdeal_le_of_single_mem Φ.lattice hσ R y.asIdeal χ hmy
  let ρ := Ray.ofToricRay Φ σ r
  have hρσ : ρ.toCone ≤ σ := Ray.toCone_ofToricRay_le Φ σ r
  have hr' : ρ.toToricRay Φ σ hρσ = r := ToricRay.toPointedCone_injective
    ((Ray.toPointedCone_toToricRay Φ ρ σ hρσ).trans (Ray.toCone_ofToricRay Φ σ r))
  refine ⟨ρ, CodimensionOnePoint.eq_of_specializes ?_⟩
  rw [coe_rayGenericPoint_eq_affineChartι R ρ σ hρσ, ← hy]
  refine Specializes.map ?_ (Φ.affineChartι R σ).continuous
  -- Points of the affine chart are primes, and specialization of primes is inclusion.
  exact (PrimeSpectrum.le_iff_specializes _ y).mp (hr' ▸ hr)

/-- The generic points of the invariant prime divisors are exactly the codimension-one points of
the toric scheme outside the dense torus. -/
theorem range_rayGenericPoint (h₀ : (⊥ : PointedCone ℝ V) ∈ Φ.cones) :
    Set.range (Φ.rayGenericPoint R) = {x : CodimensionOnePoint (Φ.finiteFanScheme R) |
      (x : Φ.finiteFanScheme R) ∉ Set.range (Φ.affineChartι R ⟨⊥, h₀⟩)} := by
  ext x
  refine ⟨?_, fun hx ↦ Φ.exists_rayGenericPoint_eq_of_notMem_range_affineChartι_bot R h₀ x hx⟩
  rintro ⟨ρ, rfl⟩
  exact Φ.rayGenericPoint_notMem_range_affineChartι_bot R ρ h₀

/-- Restricting the vanishing ideal sheaf of the boundary divisor `D_ρ` to the affine chart of
a cone `σ` containing `ρ` gives the ideal sheaf of the ray ideal of `ρ` in `R[P_σ]`. -/
theorem comap_affineChartι_vanishingIdeal_rayGenericPoint_of_le (ρ : Φ.Ray) (σ : Φ.cones)
    (hρσ : ρ.toCone ≤ σ) :
    (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure {(Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R)}, isClosed_closure⟩).comap
        (Φ.affineChartι R σ) =
      Scheme.IdealSheafData.ofIdealTop
        ((rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R (ρ.toToricRay Φ σ hρσ)).map
          (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice σ.val))).inv.hom) := by
  let p : ↥(affineChart R Φ.lattice σ.val) :=
    (⟨rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R (ρ.toToricRay Φ σ hρσ),
      inferInstance⟩ : PrimeSpectrum _)
  have hpt : (Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R) = Φ.affineChartι R σ p :=
    Φ.coe_rayGenericPoint_eq_affineChartι R ρ σ hρσ
  rw [hpt, Scheme.IdealSheafData.comap_vanishingIdeal_closure_singleton_apply,
    Scheme.IdealSheafData.vanishingIdeal_closure_singleton_eq_ofIdealTop p]

/-- Restricting the vanishing ideal sheaf of the boundary divisor `D_ρ` to the affine chart of
a cone `σ` not containing `ρ` gives the unit ideal sheaf. -/
theorem comap_affineChartι_vanishingIdeal_rayGenericPoint_of_not_le (ρ : Φ.Ray) (σ : Φ.cones)
    (hρσ : ¬ ρ.toCone ≤ σ) :
    (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure {(Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R)}, isClosed_closure⟩).comap
        (Φ.affineChartι R σ) =
      ⊤ := by
  have hnot : (Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R) ∉ Set.range (Φ.affineChartι R σ) := by
    rwa [Φ.rayGenericPoint_mem_range_affineChartι_iff R ρ σ]
  exact Scheme.IdealSheafData.comap_vanishingIdeal_closure_singleton_eq_top_of_notMem_range
    (Φ.affineChartι R σ) hnot

/-- Pulling back the vanishing ideal sheaf of the boundary divisor `D_ρ` along coefficient change
`R → S` gives the vanishing ideal sheaf of `D_ρ` over `S`. -/
theorem comap_vanishingIdeal_rayGenericPoint (S : Type u) [CommRing S] [Algebra R S]
    [IsDomain S] [IsNoetherianRing S] (ρ : Φ.Ray) :
    (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure {(Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R)}, isClosed_closure⟩).comap
        (Φ.finiteFanSchemeMap R S) =
      Scheme.IdealSheafData.vanishingIdeal
        ⟨closure {(Φ.rayGenericPoint S ρ : Φ.finiteFanScheme S)}, isClosed_closure⟩ := by
  refine Scheme.IdealSheafData.ext_of_comap_iSup_opensRange_eq_top
    (fun (σ : Φ.cones) ↦ Φ.affineChartι S σ)
    (Φ.affineChartOpenCover S).iSup_opensRange fun σ ↦ ?_
  rw [← Scheme.IdealSheafData.comap_comp, Φ.affineChartι_finiteFanSchemeMap R S σ,
    Scheme.IdealSheafData.comap_comp]
  by_cases hρσ : ρ.toCone ≤ σ
  · rw [Φ.comap_affineChartι_vanishingIdeal_rayGenericPoint_of_le R ρ σ hρσ,
      Φ.comap_affineChartι_vanishingIdeal_rayGenericPoint_of_le S ρ σ hρσ]
    dsimp only [Spec.algebraMap]
    rw [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
      rayChartIdeal_map_algebraMap]
  · rw [Φ.comap_affineChartι_vanishingIdeal_rayGenericPoint_of_not_le R ρ σ hρσ,
      Φ.comap_affineChartι_vanishingIdeal_rayGenericPoint_of_not_le S ρ σ hρσ,
      Scheme.IdealSheafData.comap_top]

end GenericPoint

/-! ### Invariant Weil divisors -/

section WeilDivisor

variable (Φ) [IsDomain R] [IsNoetherianRing R]

/-- The invariant Weil divisor `∑_ρ a_ρ D_ρ` of integer ray coefficients `a` on a finite fan, over
a Noetherian domain: the Weil divisor with coefficient `a_ρ` at the generic point of the
invariant prime divisor `D_ρ` of each ray `ρ`. -/
noncomputable def invariantWeilDivisor :
    (Φ.Ray → ℤ) →+ SchemeWeilDivisor (Φ.finiteFanScheme R) :=
  (Finsupp.mapDomain.addMonoidHom (Φ.rayGenericPoint R)).comp
    (Finsupp.linearEquivFunOnFinite ℤ ℤ Φ.Ray).symm.toAddMonoidHom

variable {Φ}

/-- The coefficient of an invariant Weil divisor at the generic point of `D_ρ` is the coefficient
of the ray `ρ`. -/
@[simp]
theorem invariantWeilDivisor_apply_rayGenericPoint (a : Φ.Ray → ℤ) (ρ : Φ.Ray) :
    Φ.invariantWeilDivisor R a (Φ.rayGenericPoint R ρ) = a ρ := by
  simp [invariantWeilDivisor, Finsupp.mapDomain_apply_of_injective (Φ.rayGenericPoint_injective R)]

/-- An invariant Weil divisor has coefficient zero at every codimension-one point that is not the
generic point of an invariant prime divisor. -/
theorem invariantWeilDivisor_apply_of_notMem_range (a : Φ.Ray → ℤ)
    {x : CodimensionOnePoint (Φ.finiteFanScheme R)} (hx : x ∉ Set.range (Φ.rayGenericPoint R)) :
    Φ.invariantWeilDivisor R a x = 0 := by
  simpa [invariantWeilDivisor] using Finsupp.mapDomain_of_notMem_range _ _ hx

/-- The ray coefficient function `Pi.single ρ n` maps to the Weil divisor `n D_ρ`.
For `n = 1`, this is the prime divisor `D_ρ`. -/
@[simp]
theorem invariantWeilDivisor_pi_single (ρ : Φ.Ray) (n : ℤ) :
    Φ.invariantWeilDivisor R (Pi.single ρ n) = Finsupp.single (Φ.rayGenericPoint R ρ) n := by
  classical
  simp [invariantWeilDivisor]

/-- The support of an invariant Weil divisor consists of the generic points of the invariant prime
divisors whose rays have nonzero coefficient. -/
theorem support_invariantWeilDivisor (a : Φ.Ray → ℤ) :
    ((Φ.invariantWeilDivisor R a).support : Set (CodimensionOnePoint (Φ.finiteFanScheme R))) =
      Φ.rayGenericPoint R '' Function.support a := by
  ext x
  by_cases hx : x ∈ Set.range (Φ.rayGenericPoint R)
  · obtain ⟨ρ, rfl⟩ := hx
    simp [(Φ.rayGenericPoint_injective R).mem_set_image]
  · rw [Finset.mem_coe, Finsupp.mem_support_iff,
      invariantWeilDivisor_apply_of_notMem_range R a hx]
    exact ⟨fun h ↦ (h rfl).elim, fun ⟨ρ, _, hρ⟩ ↦ (hx ⟨ρ, hρ⟩).elim⟩

/-- Two invariant Weil divisors agree exactly when their ray coefficients agree. -/
theorem invariantWeilDivisor_injective : Function.Injective (Φ.invariantWeilDivisor R) :=
  fun a b h ↦ funext fun ρ ↦ by
    simpa using DFunLike.congr_fun h (Φ.rayGenericPoint R ρ)

/-- A Weil divisor of the toric scheme is an integer combination of the invariant prime divisors
exactly when its coefficients vanish at the codimension-one points of the dense torus. -/
theorem mem_range_invariantWeilDivisor_iff (h₀ : (⊥ : PointedCone ℝ V) ∈ Φ.cones)
    (D : SchemeWeilDivisor (Φ.finiteFanScheme R)) :
    D ∈ Set.range (Φ.invariantWeilDivisor R) ↔
      ∀ x : CodimensionOnePoint (Φ.finiteFanScheme R),
        (x : Φ.finiteFanScheme R) ∈ Set.range (Φ.affineChartι R ⟨⊥, h₀⟩) → D x = 0 := by
  constructor
  · rintro ⟨a, rfl⟩ x hx
    refine invariantWeilDivisor_apply_of_notMem_range R a ?_
    rw [range_rayGenericPoint R h₀, Set.mem_ofPred_eq, not_not]
    exact hx
  · intro hD
    refine ⟨fun ρ ↦ D (Φ.rayGenericPoint R ρ), Finsupp.ext fun x ↦ ?_⟩
    by_cases hx : x ∈ Set.range (Φ.rayGenericPoint R)
    · obtain ⟨ρ, rfl⟩ := hx
      exact invariantWeilDivisor_apply_rayGenericPoint R _ ρ
    · rw [invariantWeilDivisor_apply_of_notMem_range R _ hx, eq_comm]
      rw [range_rayGenericPoint R h₀, Set.mem_ofPred_eq, not_not] at hx
      exact hD x hx

end WeilDivisor

end TauCeti.Toric.Fan
