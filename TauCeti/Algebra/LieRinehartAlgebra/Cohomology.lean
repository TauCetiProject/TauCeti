/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.LieRinehartAlgebra.Defs
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.LinearAlgebra.Alternating.RestrictScalars

/-!
# The Chevalley–Eilenberg complex of a Lie–Rinehart algebra

For a Lie–Rinehart algebra `(R, A, L)`, the submodule `L [⋀^Fin n]→ₗ[A] A` inside
`L [⋀^Fin n]→ₗ[R] A` is preserved by the Lie derivative action of `L` and by the
Chevalley–Eilenberg differential `TauCeti.LieModule.Cohomology.d R L A n`. Scalar restriction from
`A` to `R` is injective on alternating maps, so Cartan's identity `L_x = ι_x ∘ d + d ∘ ι_x`, the
commutation rules `[L_x, ι_y] = ι_{[x, y]}`, `[L_x, L_y] = L_{[x, y]}`, `L_x ∘ d = d ∘ L_x`,
nilpotency `d ∘ d = 0`, and the Chevalley–Eilenberg formula transfer from
`TauCeti.LieModule.Cohomology`, assembling into `cochainComplex` and Rinehart `cohomology`.

## References

* G. S. Rinehart, *Differential forms on general commutative algebras*, Trans. Amer. Math. Soc.
  108 (1963), 195–222.
* J. Huebschmann, *Poisson cohomology and quantization*, J. Reine Angew. Math. 408 (1990), 57–113.
-/

public section

open CategoryTheory Fin AlternatingMap

namespace TauCeti.LieRinehartAlgebra.Cohomology

section LieDeriv
variable (R : Type*) [CommRing R] {A L : Type*} [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

private theorem lie_restrictScalars_update_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : L) (ω : L [⋀^ι]→ₗ[A] A) (v : ι → L) (i : ι) (a : A) (y : L) :
    ⁅x, ω.restrictScalars R⁆ (Function.update v i (a • y)) =
      a • ⁅x, ω.restrictScalars R⁆ (Function.update v i y) := by
  rw [AlternatingMap.lie_apply, AlternatingMap.lie_apply]
  have hval : ⁅x, (ω.restrictScalars R) (Function.update v i (a • y))⁆ =
      a • ⁅x, ω (Function.update v i y)⁆ + ⁅x, a⁆ * ω (Function.update v i y) := by
    rw [restrictScalars_apply, ω.map_update_smul, smul_eq_mul, LieRinehartRing.leibniz_mul_right]
  have hsum : ∑ j, (ω.restrictScalars R) (Function.update (Function.update v i (a • y)) j
        ⁅x, Function.update v i (a • y) j⁆) =
      a • ∑ j, ω (Function.update (Function.update v i y) j ⁅x, Function.update v i y j⁆) +
        ⁅x, a⁆ * ω (Function.update v i y) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i), smul_add, Finset.smul_sum]
    have hdiag : (ω.restrictScalars R) (Function.update (Function.update v i (a • y)) i
          ⁅x, Function.update v i (a • y) i⁆) =
        a • ω (Function.update (Function.update v i y) i ⁅x, Function.update v i y i⁆) +
          ⁅x, a⁆ * ω (Function.update v i y) := by
      simp only [restrictScalars_apply, Function.update_self, Function.update_idem,
        LieRinehartRing.leibniz_smul_right, ω.map_update_add, ω.map_update_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl fun j hj ↦ ?_, hdiag]; · abel
    have hji := Finset.ne_of_mem_erase hj
    rw [restrictScalars_apply, Function.update_of_ne hji, Function.update_of_ne hji,
      Function.update_comm hji.symm (a • y) ⁅x, v j⁆ v,
      Function.update_comm hji.symm y ⁅x, v j⁆ v, ω.map_update_smul]
  rw [hval, hsum]; simp only [restrictScalars_apply, smul_eq_mul, mul_sub]; ring

private def lieDerivAux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : L) (ω : L [⋀^ι]→ₗ[A] A) : L [⋀^ι]→ₗ[A] A :=
  (⁅x, ω.restrictScalars R⁆ : L [⋀^ι]→ₗ[R] A).ofRestrictScalars A
    (lie_restrictScalars_update_smul R x ω)

private theorem restrictScalars_lieDerivAux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : L) (ω : L [⋀^ι]→ₗ[A] A) :
    (lieDerivAux R x ω).restrictScalars R = ⁅x, ω.restrictScalars R⁆ := by
  ext v; simp [lieDerivAux]

private def lieDerivLinear {ι : Type*} [Fintype ι] [DecidableEq ι] (x : L) :
    (L [⋀^ι]→ₗ[A] A) →ₗ[R] L [⋀^ι]→ₗ[A] A where
  toFun := lieDerivAux R x
  map_add' _ _ := restrictScalars_injective R <| by
    simp [restrictScalars_lieDerivAux, lie_add]
  map_smul' c ω := restrictScalars_injective R <| by
    simpa only [restrictScalars_lieDerivAux, restrictScalars_smul, RingHom.id_apply] using
      lie_smul c x (ω.restrictScalars R)

/-- The Lie derivative of an `A`-multilinear alternating form `ω` along `x : L`, bundled as an
`R`-bilinear map. -/
def lieDeriv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    L →ₗ[R] (L [⋀^ι]→ₗ[A] A) →ₗ[R] L [⋀^ι]→ₗ[A] A where
  toFun := lieDerivLinear R
  map_add' x y := LinearMap.ext fun ω ↦ restrictScalars_injective R <| by
    simpa only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, lieDerivLinear,
      restrictScalars_add, restrictScalars_lieDerivAux] using add_lie x y (ω.restrictScalars R)
  map_smul' c x := LinearMap.ext fun ω ↦ restrictScalars_injective R <| by
    simpa only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      lieDerivLinear, restrictScalars_smul, restrictScalars_lieDerivAux] using
      smul_lie c x (ω.restrictScalars R)

@[simp] theorem restrictScalars_lieDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : L) (ω : L [⋀^ι]→ₗ[A] A) :
    (lieDeriv R x ω).restrictScalars R = ⁅x, ω.restrictScalars R⁆ :=
  restrictScalars_lieDerivAux R x ω

@[simp] theorem lieDeriv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : L) (ω : L [⋀^ι]→ₗ[A] A) (v : ι → L) :
    lieDeriv R x ω v = ⁅x, ω v⁆ - ∑ i, ω (Function.update v i ⁅x, v i⁆) := by
  rw [← restrictScalars_apply R (lieDeriv R x ω), restrictScalars_lieDeriv]
  simpa only [restrictScalars_apply] using AlternatingMap.lie_apply x (ω.restrictScalars R) v
/-- The Lie derivative commutes with the Lie bracket: `L_{[x, y]} = [L_x, L_y]`. -/
theorem lieDeriv_lie {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : L) (ω : L [⋀^ι]→ₗ[A] A) :
    lieDeriv R ⁅x, y⁆ ω = lieDeriv R x (lieDeriv R y ω) - lieDeriv R y (lieDeriv R x ω) :=
  restrictScalars_injective R <| by
    simpa only [restrictScalars_sub, restrictScalars_lieDeriv] using
      lie_lie x y (ω.restrictScalars R)
/-- Commutator of Lie derivative and interior product: `ι_y (L_x ω) = L_x (ι_y ω) - ι_{[x,y]} ω`. -/
theorem curryLeft_lieDeriv {n : ℕ} (x y : L) (ω : L [⋀^Fin (n + 1)]→ₗ[A] A) :
    (lieDeriv R x ω).curryLeft y = lieDeriv R x (ω.curryLeft y) - ω.curryLeft ⁅x, y⁆ :=
  restrictScalars_injective R <| by
    simpa only [← curryLeft_restrictScalars, restrictScalars_lieDeriv, restrictScalars_sub] using
      AlternatingMap.curryLeft_lie x (ω.restrictScalars R) y
variable {R} in
/-- Scalar derivation formula for the Lie action on `R`-linear alternating maps `a • η`. -/
theorem lie_smul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : L) (a : A) (η : L [⋀^ι]→ₗ[R] A) :
    ⁅x, a • η⁆ = a • ⁅x, η⁆ + ⁅x, a⁆ • η := by
  ext v
  simp only [AlternatingMap.lie_apply, smul_apply, add_apply, smul_eq_mul,
    LieRinehartRing.leibniz_mul_right]
  rw [← Finset.mul_sum]
  ring
/-- Scalar derivation formula for the Lie derivative on `a • ω`. -/
@[simp] theorem lieDeriv_smul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : L) (a : A) (ω : L [⋀^ι]→ₗ[A] A) :
    lieDeriv R x (a • ω) = a • lieDeriv R x ω + ⁅x, a⁆ • ω :=
  restrictScalars_injective R <| by
    simp only [restrictScalars_lieDeriv, restrictScalars_smul, restrictScalars_add,
      lie_smul_right]
/-- Scaling the differentiating element `x` by `a : A` in degree `0` scales the Lie derivative. -/
@[simp] theorem lieDeriv_smul_left_zero (a : A) (x : L) (ω : L [⋀^Fin 0]→ₗ[A] A) :
    lieDeriv R (a • x) ω = a • lieDeriv R x ω := by
  ext v
  simp [LieRinehartRing.lie_smul_eq_mul]
end LieDeriv

section Differential
variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
variable {R A L} in
/-- Scalar derivation formula for the `R`-linear Chevalley–Eilenberg differential on `a • η`. -/
theorem lieModule_d_smul_apply :
    ∀ {n : ℕ} (a : A) (η : L [⋀^Fin n]→ₗ[R] A) (v : Fin (n + 1) → L),
      LieModule.Cohomology.d R L A n (a • η) v = a * LieModule.Cohomology.d R L A n η v +
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (⁅v i, a⁆ * η (i.removeNth v))
  | 0, a, η, v => by
    rw [LieModule.Cohomology.d_zero_apply, LieModule.Cohomology.d_zero_apply, smul_apply,
      smul_eq_mul, LieRinehartRing.leibniz_mul_right, smul_eq_mul, Fin.sum_univ_one]
    simp [Subsingleton.elim (Fin.removeNth 0 v) ![]]
  | n + 1, a, η, v => by
    rw [LieModule.Cohomology.d_succ_apply, LieModule.Cohomology.d_succ_apply, mul_add]
    simp only [smul_apply, smul_eq_mul, LieRinehartRing.leibniz_mul_right, smul_add,
      ← mul_smul_comm, Finset.sum_add_distrib, ← Finset.mul_sum]
    abel
variable {R A L} in
private theorem curryLeft_d_restrictScalars_smul :
    ∀ {n : ℕ} (ω : L [⋀^Fin n]→ₗ[A] A) (a : A) (x : L) (w : Fin n → L),
      (LieModule.Cohomology.d R L A n (ω.restrictScalars R)).curryLeft (a • x) w =
        a • (LieModule.Cohomology.d R L A n (ω.restrictScalars R)).curryLeft x w
  | 0, ω, a, x, w => by simp [LieModule.Cohomology.curryLeft_d_zero, AlternatingMap.lie_apply]
  | n + 1, ω, a, x, w => by
    simp only [LieModule.Cohomology.curryLeft_d_succ, sub_apply]
    have hlie : ⁅a • x, ω.restrictScalars R⁆ w = a * ⁅x, ω.restrictScalars R⁆ w +
        ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) • (⁅w k, a⁆ * ω.curryLeft x (k.removeNth w)) := by
      rw [AlternatingMap.lie_apply, AlternatingMap.lie_apply]
      have hterm (k : Fin (n + 1)) : ω (Function.update w k ⁅a • x, w k⁆) =
          a * ω (Function.update w k ⁅x, w k⁆) -
            (-1 : ℤ) ^ (k : ℕ) • (⁅w k, a⁆ * ω.curryLeft x (k.removeNth w)) := by
        have hbr : ⁅a • x, w k⁆ = a • ⁅x, w k⁆ - ⁅w k, a⁆ • x := by
          rw [← lie_skew, LieRinehartRing.leibniz_smul_right, neg_add, ← smul_neg, lie_skew]; abel
        rw [hbr, ω.map_update_sub, ω.map_update_smul, ω.map_update_smul, smul_eq_mul, smul_eq_mul]
        congr 1; rw [← insertNth_removeNth k x w, ω.map_insertNth, curryLeft_apply_apply,
          mul_comm (⁅w k, a⁆), smul_mul_assoc, mul_comm _ (⁅w k, a⁆)]
      simp only [restrictScalars_apply, LieRinehartRing.lie_smul_eq_mul, hterm, sub_eq_add_neg,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    rw [hlie, curryLeft_restrictScalars_apply_smul R ω a x,
      lieModule_d_smul_apply a ((ω.curryLeft x).restrictScalars R) w, curryLeft_restrictScalars]
    simp only [restrictScalars_apply, smul_eq_mul, mul_sub]; abel

/-- The Chevalley–Eilenberg differential on `A`-multilinear alternating cochains of `(R, A, L)`. -/
def d (n : ℕ) : (L [⋀^Fin n]→ₗ[A] A) →ₗ[R] L [⋀^Fin (n + 1)]→ₗ[A] A where
  toFun ω :=
    (LieModule.Cohomology.d R L A n (ω.restrictScalars R)).ofRestrictScalarsOfCurryLeftApplySMul
      A (curryLeft_d_restrictScalars_smul ω)
  map_add' _ _ := restrictScalars_injective R (by simp)
  map_smul' _ _ := restrictScalars_injective R (by simp)
variable {R A L}
@[simp] theorem restrictScalars_d (n : ℕ) (ω : L [⋀^Fin n]→ₗ[A] A) :
    (d R A L n ω).restrictScalars R = LieModule.Cohomology.d R L A n (ω.restrictScalars R) :=
  restrictScalars_ofRestrictScalarsOfCurryLeftApplySMul _ (curryLeft_d_restrictScalars_smul ω)
/-- Evaluating the Lie–Rinehart differential `d` agrees with `TauCeti.LieModule.Cohomology.d`. -/
theorem d_apply_eq_lieModule_d_apply (n : ℕ) (ω : L [⋀^Fin n]→ₗ[A] A) (v : Fin (n + 1) → L) :
    d R A L n ω v = LieModule.Cohomology.d R L A n (ω.restrictScalars R) v := by
  rw [← restrictScalars_apply R, restrictScalars_d]
/-- Cartan's formula in degree zero: the interior product of `d ω` is the Lie derivative. -/
@[simp] theorem curryLeft_d_zero (ω : L [⋀^Fin 0]→ₗ[A] A) (x : L) :
    (d R A L 0 ω).curryLeft x = lieDeriv R x ω := restrictScalars_injective R <| by
  simpa only [← curryLeft_restrictScalars, restrictScalars_d, restrictScalars_lieDeriv] using
    LieModule.Cohomology.curryLeft_d_zero (ω.restrictScalars R) x
/-- **Cartan's magic formula** for Lie–Rinehart cochains: `ι_x (d ω) = L_x ω - d (ι_x ω)`. -/
@[simp] theorem curryLeft_d_succ {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[A] A) (x : L) :
    (d R A L (n + 1) ω).curryLeft x = lieDeriv R x ω - d R A L n (ω.curryLeft x) :=
  restrictScalars_injective R <| by
    simpa only [← curryLeft_restrictScalars, restrictScalars_d, restrictScalars_sub,
      restrictScalars_lieDeriv] using LieModule.Cohomology.curryLeft_d_succ (ω.restrictScalars R) x
/-- Scaling the differentiating element `x` by `a : A` in positive degree satisfies Cartan's
formula `L_{a • x} ω = a • ι_x (d ω) + d (a • ι_x ω)`. -/
theorem lieDeriv_smul_left_succ {n : ℕ} (a : A) (x : L) (ω : L [⋀^Fin (n + 1)]→ₗ[A] A) :
    lieDeriv R (a • x) ω =
      a • (d R A L (n + 1) ω).curryLeft x + d R A L n (a • ω.curryLeft x) := by
  rw [eq_add_of_sub_eq (curryLeft_d_succ ω (a • x)).symm, map_smul, map_smul]
/-- The differential of a `0`-cochain evaluates to the anchor action on its value `ω ![]`. -/
@[simp] theorem d_zero_apply (ω : L [⋀^Fin 0]→ₗ[A] A) (v : Fin 1 → L) :
    d R A L 0 ω v = ⁅v 0, ω ![]⁆ := by
  rw [d_apply_eq_lieModule_d_apply, LieModule.Cohomology.d_zero_apply, restrictScalars_apply]
/-- **The Chevalley–Eilenberg formula** for a Lie–Rinehart cochain in positive degree. -/
theorem d_succ_apply {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[A] A) (v : Fin (n + 2) → L) :
    d R A L (n + 1) ω v = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ⁅v i, ω (i.removeNth v)⁆ +
      ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        ω (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) := by
  simpa only [d_apply_eq_lieModule_d_apply, restrictScalars_apply] using
    LieModule.Cohomology.d_succ_apply (ω.restrictScalars R) v
/-- Scalar derivation rule for `d` on `A`-multilinear cochains. -/
theorem d_smul_apply {n : ℕ} (a : A) (ω : L [⋀^Fin n]→ₗ[A] A) (v : Fin (n + 1) → L) :
    d R A L n (a • ω) v = a * d R A L n ω v +
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (⁅v i, a⁆ * ω (i.removeNth v)) := by
  simpa only [d_apply_eq_lieModule_d_apply, restrictScalars_smul, restrictScalars_apply] using
    lieModule_d_smul_apply (R := R) a (ω.restrictScalars R) v
/-- The Lie derivative commutes with the Chevalley–Eilenberg differential `d`. -/
@[simp] theorem lieDeriv_d (n : ℕ) (x : L) (ω : L [⋀^Fin n]→ₗ[A] A) :
    lieDeriv R x (d R A L n ω) = d R A L n (lieDeriv R x ω) := restrictScalars_injective R <| by
  simpa only [restrictScalars_lieDeriv, restrictScalars_d] using
    LieModule.Cohomology.lie_d n x (ω.restrictScalars R)
/-- The Chevalley–Eilenberg differential of a Lie–Rinehart algebra squares to zero. -/
@[simp] theorem d_d (n : ℕ) (ω : L [⋀^Fin n]→ₗ[A] A) : d R A L (n + 1) (d R A L n ω) = 0 :=
  restrictScalars_injective R <| by simp
variable (R A L)
/-- The Chevalley–Eilenberg differential squares to zero as a composite of linear maps. -/
@[simp] theorem d_comp_d (n : ℕ) : d R A L (n + 1) ∘ₗ d R A L n = 0 := LinearMap.ext (d_d n)
/-- The Chevalley–Eilenberg cochain complex of `(R, A, L)` in `ModuleCat R`. -/
noncomputable def cochainComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (L [⋀^Fin n]→ₗ[A] A))
    (fun n ↦ ModuleCat.ofHom (d R A L n))
    fun n ↦ by rw [← ModuleCat.ofHom_comp, d_comp_d R A L, ModuleCat.ofHom_zero]
/-- The degree-`n` term of `cochainComplex` is the `R`-module of `A`-multilinear alternating
cochains `L [⋀^Fin n]→ₗ[A] A`. -/
noncomputable def cochainComplexXIso (n : ℕ) :
    (cochainComplex R A L).X n ≅ ModuleCat.of R (L [⋀^Fin n]→ₗ[A] A) := Iso.refl _
/-- Under the canonical identifications of terms, the successor differential of `cochainComplex`
is `d`. -/
@[reassoc] theorem cochainComplex_d_succ (n : ℕ) :
    (cochainComplex R A L).d n (n + 1) ≫ (cochainComplexXIso R A L (n + 1)).hom =
      (cochainComplexXIso R A L n).hom ≫ ModuleCat.ofHom (d R A L n) := by
  simp [cochainComplex, cochainComplexXIso, CochainComplex.of_d]
variable {R A L} in
/-- The successor differential of `cochainComplex`, evaluated on an element. -/
theorem cochainComplex_d_succ_apply (n : ℕ) (ω : (cochainComplex R A L).X n) :
    (cochainComplex R A L).d n (n + 1) ω =
      (cochainComplexXIso R A L (n + 1)).inv (d R A L n ((cochainComplexXIso R A L n).hom ω)) := by
  rw [(Iso.eq_comp_inv _).mpr (cochainComplex_d_succ R A L n)]
  simp
/-- The degree-`n` Rinehart cohomology `R`-module of `(R, A, L)`. -/
noncomputable abbrev cohomology (n : ℕ) : ModuleCat R := (cochainComplex R A L).homology n
end Differential
end TauCeti.LieRinehartAlgebra.Cohomology
