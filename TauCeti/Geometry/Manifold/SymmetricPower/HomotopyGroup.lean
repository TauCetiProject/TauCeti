/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Generator
public import TauCeti.Geometry.Manifold.SymmetricPower.ProjectiveLine
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import TauCeti.Topology.Sym.Basic

/-!
# The second homotopy group of a symmetric power of the Riemann sphere

The binary form identifies the `n`-th symmetric power of the Riemann sphere with complex
projective space (`Sym.binaryFormDiffeomorph`). Read in the sphere-quotient model of `CPⁿ`, this
is a homeomorphism `Sym.homeomorphComplexProjectiveSpace : Sym (OnePoint ℂ) n ≃ₜ CPⁿ`, along which
the homotopy theory of `CPⁿ` carries over to the symmetric power:

* `Sym (OnePoint ℂ) n` is simply connected (`Sym.instSimplyConnectedSpaceOnePointComplex`);
* for `n ≥ 1`, its second homotopy group is infinite cyclic, at every base point
  (`Sym.pi2MulEquivInt`), by the isomorphism `π₂(CPⁿ) ≃* ℤ` of the Hopf fibration
  (`TauCeti.ComplexProjectiveSpace.pi2MulEquivInt`).

The classes of the spheres along which some of the points move together are computed. Fix an
unordered tuple `s` of `m` points and let `k` further points move together over the Riemann
sphere: the sphere `z ↦ k • z + s` of `Sym (OnePoint ℂ) (k + m)` is sent to `k`
(`Sym.pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate`). Indeed, with the points of `s`
written `[wᵢ₀ : wᵢ₁]` and `Q = ∏ᵢ (wᵢ₁ X - wᵢ₀)`, the binary form of `k • z + s` at a finite point
`z` has the coefficients of `(X - z) ^ k Q`. These are polynomials of degree at most `k` in `z`,
whose coefficients of `z ^ k` are those of `(-1) ^ k Q`, the binary form of `k • ∞ + s`. So the
sphere is a polynomial sphere of degree `k` in `CPᵏ⁺ᵐ`, whose class is `k` times the generator
(`TauCeti.ComplexProjectiveSpace.pi2MulEquivInt_map_riemannSphereSquare_of_polynomial`).

In particular the sphere of a single moving point, `z ↦ z + s`, generates `π₂(Sym^(m+1)(S²)) ≅ ℤ`
(`Sym.pi2MulEquivInt_symm_ofAdd_one`), and the diagonal sphere `z ↦ n • z` is `n` times the
generator. For a Heegaard diagram on the sphere with `m + 2` basepoints, whose symmetric product is
`Sym^(m+1)(S²)`, the sphere of one moving point is the sphere class of Heegaard Floer homology.

## Main declarations

* `Sym.homeomorphComplexProjectiveSpace`: the homeomorphism `Sym (OnePoint ℂ) n ≃ₜ CPⁿ`.
* `Sym.instSimplyConnectedSpaceOnePointComplex`: the symmetric powers of the Riemann sphere are
  simply connected.
* `Sym.pi2MulEquivInt`: `π₂(Sym^n(S²)) ≃* ℤ` for `n ≥ 1`.
* `Sym.pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate`: the sphere `z ↦ k • z + s` is
  sent to `k`.
* `Sym.pi2MulEquivInt_symm_ofAdd_one`: the sphere `z ↦ z + s` generates `π₂`.
* `Sym.pi2MulEquivInt_map_riemannSphereSquare_replicate`: the diagonal sphere `z ↦ n • z` is sent
  to `n`.

## References

* I. G. Macdonald, *Symmetric products of an algebraic curve*, Topology **1** (1962), 319–343
  (the symmetric products of a curve; `Sym^n(ℙ¹) ≅ ℙⁿ` is the genus-zero case).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), 1027–1158, Section 2.4 (`π₂` of the symmetric
  products of a surface and the sphere class).
-/

public section

open HomotopyGroup Metric Polynomial TauCeti
open scoped LinearAlgebra.Projectivization OnePoint

namespace Sym

/-! ### Binary forms with points moving together -/

section BinaryForm

variable {K : Type*} [Field K] {m : ℕ}

/-- **Binary forms with `k` points moving together.** For an unordered tuple `t` of `m` points of
the projective line there is a polynomial `Q`, the binary form of `t`, such that for every point
`[u]` the binary form of `k` copies of `[u]` together with `t` has the coefficients of
`(u₁ X - u₀) ^ k Q`. -/
private theorem exists_binaryForm_append_replicate (t : Sym (ℙ K (Fin 2 → K)) m) (k : ℕ) :
    ∃ Q : K[X], ∀ (u : Fin 2 → K) (hu : u ≠ 0), ∃ h,
      binaryForm ((replicate k (Projectivization.mk K u hu)).append t) =
        Projectivization.mk K
          (fun j : Fin (k + m + 1) => ((C (u 1) * X - C (u 0)) ^ k * Q).coeff j) h := by
  obtain ⟨q, rfl⟩ := ofFn_surjective t
  refine ⟨∏ i, (C ((q i).rep 1) * X - C ((q i).rep 0)), fun u hu => ?_⟩
  set V : Fin (k + m) → Fin 2 → K := Fin.append (fun _ => u) fun i => (q i).rep
  have hV : ∀ i, V i ≠ 0 :=
    Fin.addCases (fun _ => by simpa [V] using hu) fun i => by simpa [V] using (q i).rep_ne_zero
  have htuple : (replicate k (Projectivization.mk K u hu)).append (ofFn q) =
      ofFn fun i => Projectivization.mk K (V i) (hV i) := by
    rw [← ofFn_const, ← ofFn_fin_append]
    congr 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [V]
  have hcoeff : binaryFormCoeff V =
      fun j : Fin (k + m + 1) => ((C (u 1) * X - C (u 0)) ^ k *
        ∏ i, (C ((q i).rep 1) * X - C ((q i).rep 0))).coeff j := by
    funext j
    simp [binaryFormCoeff_apply, Fin.prod_univ_add, V]
  refine ⟨hcoeff ▸ binaryFormCoeff_ne_zero hV, ?_⟩
  rw [htuple, binaryForm_ofFn_mk]
  simp_rw [hcoeff]

end BinaryForm

/-! ### The coefficients as polynomials in the moving point -/

/-- The `j`-th coefficient of `(X - z) ^ k Q` as a polynomial in `z`:
`∑_{a + b = j} (k choose a) (-1) ^ (k - a) Q_b z ^ (k - a)`. -/
private noncomputable def movingCoeff (k : ℕ) (Q : ℂ[X]) (j : ℕ) : ℂ[X] :=
  ∑ x ∈ Finset.antidiagonal j, C ((k.choose x.1 : ℂ) * (-1) ^ (k - x.1) * Q.coeff x.2) *
    X ^ (k - x.1)

private theorem eval_movingCoeff (k : ℕ) (Q : ℂ[X]) (j : ℕ) (z : ℂ) :
    (movingCoeff k Q j).eval z = ((X - C z) ^ k * Q).coeff j := by
  rw [movingCoeff, eval_finsetSum, coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, eval_mul, eval_C, eval_pow, eval_X, neg_pow]
  ring

private theorem natDegree_movingCoeff_le (k : ℕ) (Q : ℂ[X]) (j : ℕ) :
    (movingCoeff k Q j).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

private theorem coeff_movingCoeff_self (k : ℕ) (Q : ℂ[X]) (j : ℕ) :
    (movingCoeff k Q j).coeff k = (-1) ^ k * Q.coeff j := by
  simp only [movingCoeff, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (0, j)]
  · simp
  · rintro ⟨a, b⟩ hmem hab
    rw [Finset.mem_antidiagonal] at hmem
    rcases le_or_gt a k with hak | hak
    · have ha : a ≠ 0 := fun ha => hab (by simp_all)
      simp [show k ≠ k - a by omega]
    · simp [Nat.choose_eq_zero_of_lt hak]
  · simp

/-! ### The homeomorphism with complex projective space -/

variable {n : ℕ}

/-- **The symmetric power of the Riemann sphere is homeomorphic to `CPⁿ`**: the binary form
`Sym.binaryFormDiffeomorph`, followed by the identification of the projectivization of `ℂⁿ⁺¹` with
the sphere-quotient model `TauCeti.ComplexProjectiveSpace n`. -/
noncomputable def homeomorphComplexProjectiveSpace :
    Sym (OnePoint ℂ) n ≃ₜ ComplexProjectiveSpace n :=
  letI := symChartedSpace (K := ℂ) (α := OnePoint ℂ) (n := n)
  binaryFormDiffeomorph.toHomeomorph.trans
    (ComplexProjectiveSpace.homeomorphProjectivization n).symm

/-- The homeomorphism `Sym (OnePoint ℂ) n ≃ₜ CPⁿ`, read in the projectivization, is the binary
form. -/
@[simp]
theorem homeomorphProjectivization_homeomorphComplexProjectiveSpace (t : Sym (OnePoint ℂ) n) :
    ComplexProjectiveSpace.homeomorphProjectivization n (homeomorphComplexProjectiveSpace t) =
      binaryForm (t.map (OnePoint.equivProjectivization ℂ)) := by
  let := symChartedSpace (K := ℂ) (α := OnePoint ℂ) (n := n)
  simp [homeomorphComplexProjectiveSpace]

/-- **The symmetric powers of the Riemann sphere are simply connected**, as `CPⁿ` is. -/
instance instSimplyConnectedSpaceOnePointComplex : SimplyConnectedSpace (Sym (OnePoint ℂ) n) :=
  (homeomorphComplexProjectiveSpace (n := n)).toHomotopyEquiv.simplyConnectedSpace

/-! ### The second homotopy group -/

/-- **`π₂` of the `n`-th symmetric power of the Riemann sphere is `ℤ`**, for `n ≥ 1`: the
homeomorphism `Sym (OnePoint ℂ) n ≃ₜ CPⁿ` followed by the isomorphism `π₂(CPⁿ) ≃* ℤ` of the Hopf
fibration, at a base point `t` sent to the class of a unit vector `v`. Every point of `CPⁿ` is such
a class (`TauCeti.ComplexProjectiveSpace.mk_surjective`). -/
noncomputable def pi2MulEquivInt (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (hn : n ≠ 0)
    {t : Sym (OnePoint ℂ) n}
    (ht : homeomorphComplexProjectiveSpace t = ComplexProjectiveSpace.mk n v) :
    HomotopyGroup (Fin 2) (Sym (OnePoint ℂ) n) t ≃* Multiplicative ℤ :=
  (homeomorphMulEquivOfEq homeomorphComplexProjectiveSpace ht).trans
    (ComplexProjectiveSpace.pi2MulEquivInt v hn)

/-- `π₂(Sym^n(S²)) ≃* ℤ` evaluated on a class `a`: push `a` forward to `CPⁿ` and apply
`π₂(CPⁿ) ≃* ℤ`. -/
theorem pi2MulEquivInt_apply (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (hn : n ≠ 0)
    {t : Sym (OnePoint ℂ) n}
    (ht : homeomorphComplexProjectiveSpace t = ComplexProjectiveSpace.mk n v)
    (a : HomotopyGroup (Fin 2) (Sym (OnePoint ℂ) n) t) :
    pi2MulEquivInt v hn ht a = ComplexProjectiveSpace.pi2MulEquivInt v hn
      (HomotopyGroup.map ⟨_, homeomorphComplexProjectiveSpace.continuous⟩ ht a) :=
  (rfl)

/-- **The class of the sphere of `k` points moving together.** Let `s` be an unordered tuple of `m`
points of the Riemann sphere and `w` the sphere `z ↦ k • z + s` of `Sym (OnePoint ℂ) (k + m)`, with
`k + m ≥ 1`. Read through the standard sphere `TauCeti.riemannSphereSquare` of the Riemann sphere
and based at `w ∞ = k • ∞ + s`, its class is sent to `k` by `π₂(Sym^(k+m)(S²)) ≃* ℤ`. -/
theorem pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate {k m : ℕ} (hn : k + m ≠ 0)
    (s : Sym (OnePoint ℂ) m) {w : C(OnePoint ℂ, Sym (OnePoint ℂ) (k + m))}
    (hw : ∀ z, w z = (replicate k z).append s)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (k + m + 1))) 1)
    (hv : homeomorphComplexProjectiveSpace (w ∞) = ComplexProjectiveSpace.mk (k + m) v) :
    pi2MulEquivInt v hn hv (HomotopyGroup.map w rfl ⟦riemannSphereSquare⟧) =
      Multiplicative.ofAdd (k : ℤ) := by
  obtain ⟨Q, hQ⟩ :=
    exists_binaryForm_append_replicate (s.map (OnePoint.equivProjectivization ℂ)) k
  -- The binary form of `w z`, read in the projectivization.
  have hform (z : OnePoint ℂ) : ComplexProjectiveSpace.homeomorphProjectivization (k + m)
      (homeomorphComplexProjectiveSpace (w z)) =
        binaryForm ((replicate k (OnePoint.equivProjectivization ℂ z)).append
          (s.map (OnePoint.equivProjectivization ℂ))) := by
    rw [homeomorphProjectivization_homeomorphComplexProjectiveSpace, hw, map_append,
      map_replicate]
  rw [pi2MulEquivInt_apply]
  refine (congrArg (ComplexProjectiveSpace.pi2MulEquivInt v hn)
    (map_comp_apply _ hv w rfl _)).trans ?_
  refine ComplexProjectiveSpace.pi2MulEquivInt_map_riemannSphereSquare_of_polynomial hn
    (P := fun j => movingCoeff k Q j) (fun j => natDegree_movingCoeff_le k Q j) ?_ (fun z => ?_)
    v hv
  · obtain ⟨h, he⟩ := hQ ![1, 0] (by simp)
    have hP : (fun j : Fin (k + m + 1) => (movingCoeff k Q j).coeff k) =
        fun j : Fin (k + m + 1) => ((C ((![1, 0] : Fin 2 → ℂ) 1) * X -
          C ((![1, 0] : Fin 2 → ℂ) 0)) ^ k * Q).coeff j := by
      funext j
      rw [coeff_movingCoeff_self, show (C ((![1, 0] : Fin 2 → ℂ) 1) * X -
        C ((![1, 0] : Fin 2 → ℂ) 0)) ^ k = C ((-1) ^ k) by simp, coeff_C_mul]
    refine ⟨hP ▸ h, ?_⟩
    rw [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hform,
      OnePoint.equivProjectivization_apply_infinity, he]
    simp_rw [hP]
  · obtain ⟨h, he⟩ := hQ ![z, 1] (by simp)
    have hP : (fun j : Fin (k + m + 1) => (movingCoeff k Q j).eval z) =
        fun j : Fin (k + m + 1) => ((C ((![z, 1] : Fin 2 → ℂ) 1) * X -
          C ((![z, 1] : Fin 2 → ℂ) 0)) ^ k * Q).coeff j := by
      funext j
      simp [eval_movingCoeff]
    refine ⟨hP ▸ h, ?_⟩
    rw [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hform,
      OnePoint.equivProjectivization_apply_coe, he]
    simp_rw [hP]

/-- **The sphere of one moving point generates `π₂`.** Let `s` be an unordered tuple of `m` points
of the Riemann sphere and `w` the sphere `z ↦ z + s` of `Sym (OnePoint ℂ) (1 + m)`. Read through the
standard sphere of the Riemann sphere and based at `w ∞ = ∞ + s`, its class is the generator of
`π₂(Sym^(1+m)(S²)) ≃* ℤ`. -/
theorem pi2MulEquivInt_symm_ofAdd_one {m : ℕ} (s : Sym (OnePoint ℂ) m)
    {w : C(OnePoint ℂ, Sym (OnePoint ℂ) (1 + m))} (hw : ∀ z, w z = (replicate 1 z).append s)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + m + 1))) 1)
    (hv : homeomorphComplexProjectiveSpace (w ∞) = ComplexProjectiveSpace.mk (1 + m) v) :
    (pi2MulEquivInt v (by omega) hv).symm (Multiplicative.ofAdd 1) =
      HomotopyGroup.map w rfl ⟦riemannSphereSquare⟧ :=
  (MulEquiv.symm_apply_eq _).2
    (pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate (by omega) s hw v hv).symm

/-- **The diagonal sphere is `n` times the generator.** The sphere `z ↦ n • z` of the `n`-th
symmetric power of the Riemann sphere, `n ≥ 1`, read through the standard sphere of the Riemann
sphere and based at `n • ∞`, is sent to `n` by `π₂(Sym^n(S²)) ≃* ℤ`. -/
theorem pi2MulEquivInt_map_riemannSphereSquare_replicate (hn : n ≠ 0)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (hv : homeomorphComplexProjectiveSpace (replicate n ∞) = ComplexProjectiveSpace.mk n v) :
    pi2MulEquivInt v hn hv (HomotopyGroup.map ⟨fun z => replicate n z, continuous_replicate⟩ rfl
      ⟦riemannSphereSquare⟧) = Multiplicative.ofAdd (n : ℤ) :=
  pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate (m := 0) hn .nil
    (fun z => Sym.coe_injective (by simp [Sym.coe_append])) v hv

end Sym
