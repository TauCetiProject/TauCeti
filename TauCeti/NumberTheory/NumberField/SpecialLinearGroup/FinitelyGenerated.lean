/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.GroupTheory.Schreier
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.GroupTheory.GroupAction.FinitelyGenerated
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.LineStabilizer
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ToLin
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.LinearAlgebra.Projectivization.Reduction
import TauCeti.NumberTheory.DiophantineApproximation.NumberField
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.RingTheory.DedekindDomain.SInteger.Localization

/-!
# `SL₂` over the `S`-integers of a number field is finitely generated

Let `K` be a number field, `S` a finite set of finite primes and `A = 𝓞_{K,S}` the ring of
`S`-integers. Then `SL(2, A)` is finitely generated, and so is each of its subgroups of finite
index. No assumption is made on the units of `A`: the theorem covers `SL(2, ℤ)` and the Bianchi
groups `SL(2, 𝓞 K)` for `K` imaginary quadratic, whose unit groups are finite.

The proof studies the action on the cusps, the points of the projective line `ℙ¹(K)`. Represent two
cusps by vectors `v, w ∈ (𝓞 K)²`.

* For each bound `C`, the pairs with `det (v, w) ≠ 0` and `|N(det (v, w))| ≤ C` form finitely many
  orbits under `SL(2, 𝓞 K)`, up to multiplying `w` by units: there are finitely many ideals of
  norm at most `C`, and finitely many orbits of matrices of a given nonzero determinant.
* For a suitable `C`, any two cusps are joined by a chain in which consecutive cusps have
  representatives of this kind. This is descent on `|N(z)|` for the cusp `(y, z)`, by Dirichlet's
  approximation theorem in `K`. Over `ℤ` and for `C = 1` the cusps and these pairs form the Farey
  graph; here `C` depends on `K`.
* The stabilizers of cusps in `SL(2, A)` are finitely generated.

These three facts give finite generation (`MulAction.isMulFG_of_eqvGen`).

## Main results

* `NumberField.isMulFG_specialLinearGroup_of_isLocalization_away`: `SL(2, A)` is finitely generated
  for every localization `A = 𝓞 K[1/s]`.
* `NumberField.isMulFG_specialLinearGroup_integer`: `SL(2, A)` is finitely generated for the ring
  `A` of `S`-integers, `S` finite.
* `NumberField.isMulFG_of_finiteIndex_specialLinearGroup_integer`: so are its subgroups of finite
  index.
* `NumberField.isMulFG_specialLinearGroup_ringOfIntegers`: `SL(2, 𝓞 K)` is finitely generated.

## References

* J.-P. Serre, *Le problème des groupes de congruence pour `SL₂`*, Ann. of Math. 92 (1970),
  489–527, §1.2, for the statement. The proof here is a direct one, not taken from there.
-/

public section

open IsDedekindDomain Matrix MulAction Relation
open scoped LinearAlgebra.Projectivization MatrixGroups nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K]

/-- The cusp `[1 : 0]`. -/
private def cuspInfty (K : Type*) [Field K] : ℙ K (Fin 2 → K) :=
  .mk K ![1, 0] fun h ↦ one_ne_zero (congrFun h 0)

open scoped Classical in
/-- The cusp represented by a vector of integers; `[1 : 0]` for the zero vector. -/
private noncomputable def cusp (v : Fin 2 → 𝓞 K) : ℙ K (Fin 2 → K) :=
  if h : algebraMap (𝓞 K) K ∘ v ≠ 0 then .mk K _ h else cuspInfty K

private theorem algebraMap_comp_ne_zero_iff {v : Fin 2 → 𝓞 K} :
    algebraMap (𝓞 K) K ∘ v ≠ 0 ↔ v ≠ 0 :=
  Function.comp_ne_zero_iff v RingOfIntegers.coe_injective (map_zero _)

private theorem cusp_of_ne_zero {v : Fin 2 → 𝓞 K} (hv : v ≠ 0) :
    cusp v = .mk K _ (algebraMap_comp_ne_zero_iff.2 hv) :=
  dite_eq_left _

/-- Proportional vectors represent the same cusp. -/
private theorem cusp_eq_cusp {v w : Fin 2 → 𝓞 K} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : v 0 * w 1 = v 1 * w 0) : cusp v = cusp w := by
  rw [cusp_of_ne_zero hv, cusp_of_ne_zero hw, Projectivization.mk_eq_mk_iff_det_eq_zero,
    det_fin_two]
  simp [← map_mul, h]

section Action

variable {A : Type*} [CommRing A] [Algebra (𝓞 K) A] [Algebra A K] [IsScalarTower (𝓞 K) A K]

/-- The action of `SL(2, A)` on the cusps. -/
private abbrev cuspAction (A K : Type*) [Field K] [CommRing A] [Algebra A K] :
    MulAction SL(2, A) (ℙ K (Fin 2 → K)) :=
  .compHom _ (SpecialLinearGroup.map (algebraMap A K))

-- low priority, so that `SL(2, K)` acts by Mathlib's instance
attribute [local instance low] cuspAction

/-- The action of `SL(2, 𝓞 K)` on cusps in terms of vectors. -/
private theorem map_smul_cusp (g : SL(2, 𝓞 K)) {v : Fin 2 → 𝓞 K} (hv : v ≠ 0) :
    SpecialLinearGroup.map (algebraMap (𝓞 K) A) g • cusp v = cusp (g • v) := by
  have hg : SpecialLinearGroup.map (algebraMap A K)
        (SpecialLinearGroup.map (algebraMap (𝓞 K) A) g) =
      SpecialLinearGroup.map (algebraMap (𝓞 K) K) g := by
    rw [← MonoidHom.comp_apply, SpecialLinearGroup.map_comp_map, ← IsScalarTower.algebraMap_eq]
  rw [cusp_of_ne_zero hv, cusp_of_ne_zero ((smul_ne_zero_iff_ne g).2 hv), compHom_smul_def, hg,
    Projectivization.smul_mk]
  simp only [SpecialLinearGroup.map_smul_comp]

variable [NumberField K]

variable (K A) in
/-- **Finitely many orbits of pairs of nearby cusps.** For each `C` there is a finite set `V` of
cusps such that any two cusps with representatives of nonzero determinant of norm at most `C` can
be moved into `V` by one element of `SL(2, A)`. -/
private theorem exists_finite_forall_exists_smul_mem (C : ℕ) :
    ∃ V : Set (ℙ K (Fin 2 → K)), V.Finite ∧ ∀ v w : Fin 2 → 𝓞 K, v 0 * w 1 - v 1 * w 0 ≠ 0 →
      (Algebra.norm ℤ (v 0 * w 1 - v 1 * w 0)).natAbs ≤ C →
        ∃ k : SL(2, A), k • cusp v ∈ V ∧ k • cusp w ∈ V := by
  obtain ⟨T, hTfin, hT0, hT⟩ := RingOfIntegers.exists_finite_forall_associated_of_natAbs_norm_le K C
  let V (m : 𝓞 K) : Set (ℙ K (Fin 2 → K)) :=
    Set.range fun p : orbitRel.Quotient SL(2, 𝓞 K) (FixedDetMatrix (Fin 2) (𝓞 K) m) × Fin 2 ↦
      cusp fun i ↦ p.1.out.val i p.2
  refine ⟨⋃ m ∈ T, V m, hTfin.biUnion fun m hm ↦ ?_, fun v w h0 hC ↦ ?_⟩
  · have : Finite (𝓞 K ⧸ Ideal.span {m}) :=
      Ring.HasFiniteQuotients.finiteQuotient (by simpa using hT0 m hm)
    have := FixedDetMatrices.finite_orbitRel_quotient (ι := Fin 2)
      (mem_nonZeroDivisors_of_ne_zero (hT0 m hm))
    exact Set.finite_range _
  · obtain ⟨m, hm, u, hu⟩ := hT _ h0 hC
    have hv : v ≠ 0 := by rintro rfl; simp at h0
    have hw : w ≠ 0 := by rintro rfl; simp at h0
    -- the matrix with columns `v` and `u w`, of determinant `m`
    let M : FixedDetMatrix (Fin 2) (𝓞 K) m := .mk !![v 0, u * w 0; v 1, u * w 1] (by
      rw [det_fin_two_of, ← hu]; ring)
    let q : orbitRel.Quotient SL(2, 𝓞 K) (FixedDetMatrix (Fin 2) (𝓞 K) m) := Quotient.mk _ M
    obtain ⟨g, hg⟩ : ∃ g : SL(2, 𝓞 K), g • M = q.out :=
      orbitRel_apply.1 (Quotient.exact q.out_eq)
    have hcol (j : Fin 2) : g • (fun i ↦ M.val i j) = fun i ↦ q.out.val i j := by
      rw [← hg]
      ext i
      rw [SpecialLinearGroup.smul_fin_two_apply, FixedDetMatrices.smul_coe_apply]
    have hw' : (fun i ↦ M.val i 1) ≠ 0 := fun h ↦ hw (funext fun i ↦ by
      have := congrFun h i
      fin_cases i <;> simpa [M] using this)
    have hv' : (fun i ↦ M.val i 0) = v := by ext i; fin_cases i <;> simp [M]
    have hwM : cusp w = cusp fun i ↦ M.val i 1 := cusp_eq_cusp hw hw' (by simp [M]; ring)
    refine ⟨SpecialLinearGroup.map (algebraMap (𝓞 K) A) g, Set.mem_biUnion hm ⟨(q, 0), ?_⟩,
      Set.mem_biUnion hm ⟨(q, 1), ?_⟩⟩
    · exact (congrArg cusp (hcol 0).symm).trans (by rw [map_smul_cusp g hv, hv'])
    · exact (congrArg cusp (hcol 1).symm).trans (by rw [hwM, map_smul_cusp g hw'])

/-- **Connectedness of the cusps.** For some `C`, let `r` be a relation on cusps that holds
whenever two cusps have representatives of nonzero determinant of norm at most `C`. Then each cusp
is joined to `[1 : 0]` by a chain of pairs related by `r`. -/
private theorem exists_forall_eqvGen_cuspInfty (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℕ, ∀ r : ℙ K (Fin 2 → K) → ℙ K (Fin 2 → K) → Prop,
      (∀ v w : Fin 2 → 𝓞 K, v 0 * w 1 - v 1 * w 0 ≠ 0 →
        (Algebra.norm ℤ (v 0 * w 1 - v 1 * w 0)).natAbs ≤ C → r (cusp v) (cusp w)) →
      ∀ x, EqvGen r (cuspInfty K) x := by
  obtain ⟨C, hC⟩ := exists_natAbs_norm_lt_and_natAbs_norm_mul_sub_mul_le K
  refine ⟨C, fun r hr x ↦ ?_⟩
  have key (n : ℕ) : ∀ v : Fin 2 → 𝓞 K, v ≠ 0 → (Algebra.norm ℤ (v 1)).natAbs = n →
      EqvGen r (cuspInfty K) (cusp v) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro v hv rfl
      have hinf : cuspInfty K = cusp ![1, 0] := by
        have h : (![1, 0] : Fin 2 → 𝓞 K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
        rw [cusp_of_ne_zero h, cuspInfty]
        congr 1
        ext i
        fin_cases i <;> simp
      by_cases h1 : v 1 = 0
      · rw [hinf, cusp_eq_cusp (fun h ↦ one_ne_zero (congrFun h 0)) hv (by simp [h1])]
        exact .refl _
      · obtain ⟨p, q, hpq, hlt, hle⟩ := hC (v 0) (v 1) h1
        have hw : ![p, q] ≠ 0 := by
          intro h
          exact hpq.elim (· (congrFun h 0)) (· (congrFun h 1))
        have hwv : EqvGen r (cusp v) (cusp ![p, q]) := by
          by_cases h0 : v 0 * q - p * v 1 = 0
          · rw [cusp_eq_cusp hv hw (by simpa [mul_comm (v 1)] using sub_eq_zero.1 h0)]
            exact .refl _
          · exact .rel _ _ (hr _ _ (by simpa [mul_comm (v 1)] using h0)
              (by simpa [mul_comm (v 1)] using hle))
        exact (ih _ hlt _ hw rfl).trans _ _ _ hwv.symm
  obtain ⟨v, hv, rfl⟩ := Projectivization.exists_mk_algebraMap_comp_eq (𝓞 K) x
  have hv0 : v ≠ 0 := algebraMap_comp_ne_zero_iff.1 hv
  rw [← cusp_of_ne_zero hv0]
  exact key _ v hv0 rfl

/-- The case of `NumberField.isMulFG_specialLinearGroup_of_isLocalization_away` in which `A` is
given with an embedding into `K`. -/
private theorem isMulFG_specialLinearGroup_of_away [IsFractionRing A K] (s : 𝓞 K)
    [IsLocalization.Away s A] : IsMulFG SL(2, A) := by
  obtain ⟨C, hC⟩ := exists_forall_eqvGen_cuspInfty K
  obtain ⟨V, hV, hVC⟩ := exists_finite_forall_exists_smul_mem K A C
  refine isMulFG_of_eqvGen (hV.insert (cuspInfty K)) (Set.mem_insert _ _) (fun x _ ↦ ?_)
    fun g ↦ hC _ (fun v w h0 hle ↦ ?_) _
  · rw [← TauCeti.MulAction.comap_stabilizer_eq_of_injOn (Set.injOn_id .univ)
      (fun _ ↦ Set.mem_univ _) fun _ ↦ compHom_smul_def _ _ _, id_eq]
    exact SpecialLinearGroup.isMulFG_comap_stabilizer s x
  · obtain ⟨k, hv, hw⟩ := hVC v w h0 hle
    exact ⟨k, Set.mem_insert_of_mem _ hv, Set.mem_insert_of_mem _ hw⟩

end Action

variable [NumberField K]

/-- **`SL₂` over `𝓞 K[1/s]` is finitely generated**, for every number field `K` and `s ∈ 𝓞 K`. -/
theorem isMulFG_specialLinearGroup_of_isLocalization_away {A : Type*} [CommRing A]
    [Algebra (𝓞 K) A] (s : 𝓞 K) [IsLocalization.Away s A] : IsMulFG SL(2, A) := by
  obtain rfl | hs := eq_or_ne s 0
  · -- `A` is the zero ring
    have : Subsingleton A := IsLocalization.subsingleton (Submonoid.mem_powers (0 : 𝓞 K))
    infer_instance
  · have hsK : IsUnit (algebraMap (𝓞 K) K s) := .mk0 _ (by simpa using hs)
    let _ : Algebra A K := (IsLocalization.Away.lift s hsK).toAlgebra
    have : IsScalarTower (𝓞 K) A K := .of_algebraMap_eq' (IsLocalization.Away.lift_comp s hsK).symm
    have : IsFractionRing A K :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers s) A K
    exact isMulFG_specialLinearGroup_of_away (K := K) s

variable (K)

/-- **`SL₂` over the ring of integers of a number field is finitely generated.** -/
instance isMulFG_specialLinearGroup_ringOfIntegers : IsMulFG SL(2, 𝓞 K) := by
  have : IsLocalization.Away (1 : 𝓞 K) (𝓞 K) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
  exact isMulFG_specialLinearGroup_of_isLocalization_away (1 : 𝓞 K)

/-- **`SL₂` over the `S`-integers of a number field is finitely generated**, for every finite set
`S` of finite primes. There is no assumption on the rank of the group of `S`-units. -/
instance isMulFG_specialLinearGroup_integer (S : Set (HeightOneSpectrum (𝓞 K))) [Finite S] :
    IsMulFG SL(2, S.integer K) := by
  obtain ⟨s, -, hs⟩ := exists_integer_isLocalization_away K S
  exact isMulFG_specialLinearGroup_of_isLocalization_away s

/-- **Subgroups of finite index in `SL₂` over the `S`-integers of a number field are finitely
generated**, for every finite set `S` of finite primes. -/
theorem isMulFG_of_finiteIndex_specialLinearGroup_integer (S : Set (HeightOneSpectrum (𝓞 K)))
    [Finite S] (H : Subgroup SL(2, S.integer K)) [H.FiniteIndex] : IsMulFG H :=
  inferInstance

end NumberField
