/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.TensorProduct

/-!
# R-matrices of bialgebras

An R-matrix of a bialgebra `H` over a commutative semiring `k` is a unit `R` of `H ⊗[k] H` such
that `Δᵒᵖ(h) = R Δ(h) R⁻¹` for all `h : H`, `(Δ ⊗ id) R = R₁₃ R₂₃` and `(id ⊗ Δ) R = R₁₃ R₁₂`.
A bialgebra with an R-matrix is a quasitriangular bialgebra.

For `R = Σ aᵢ ⊗ bᵢ`, the legs of `R` in `(H ⊗[k] H) ⊗[k] H` are the images of `R` under three
algebra maps of Mathlib:

* `R₁₂ = Σ (aᵢ ⊗ bᵢ) ⊗ 1` is `Algebra.TensorProduct.includeLeft R`;
* `R₁₃ = Σ (aᵢ ⊗ 1) ⊗ bᵢ` is `Algebra.TensorProduct.map includeLeft (AlgHom.id k H) R`;
* `R₂₃ = Σ (1 ⊗ aᵢ) ⊗ bᵢ` is `Algebra.TensorProduct.map includeRight (AlgHom.id k H) R`.

The identity for `Δ ⊗ id` lives in `(H ⊗[k] H) ⊗[k] H` and uses these legs. The identity for
`id ⊗ Δ` lives in `H ⊗[k] (H ⊗[k] H)` and uses the legs `R₁₃ = Σ aᵢ ⊗ (1 ⊗ bᵢ)` and
`R₁₂ = Σ aᵢ ⊗ (bᵢ ⊗ 1)` of that bracketing. The Yang-Baxter equation is stated in
`(H ⊗[k] H) ⊗[k] H`.

## Main definitions

* `TauCeti.RMatrix k H`: the R-matrices of the bialgebra `H`.
* `TauCeti.RMatrix.map`: the image `(f ⊗ f) R` of an R-matrix under a surjective bialgebra
  morphism `f`, in particular under a bialgebra equivalence.
* `TauCeti.RMatrix.ofIsCocomm`: the R-matrix `1` of a cocommutative bialgebra.

## Main statements

* `TauCeti.RMatrix.comm_comul_eq`: `Δᵒᵖ(h) = R Δ(h) R⁻¹`.
* `TauCeti.RMatrix.includeLeft_mul_map_comul`: `R₁₂ (Δ ⊗ id)(y) = (Δᵒᵖ ⊗ id)(y) R₁₂`.
* `TauCeti.RMatrix.projectRight_R` and `TauCeti.RMatrix.projectLeft_R`: the counit identities
  `(ε ⊗ id) R = 1` and `(id ⊗ ε) R = 1`. The same identities hold for `R⁻¹`.
* `TauCeti.RMatrix.comul_right_inv`: `(id ⊗ Δ) R⁻¹ = R₁₂⁻¹ R₁₃⁻¹`.
* `TauCeti.RMatrix.yang_baxter`: the Yang-Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Definition 8.3.1.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter VIII.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti

open _root_.Algebra.TensorProduct in
/-- An R-matrix of a bialgebra `H` over `k`: a unit `R` of `H ⊗[k] H` with
`Δᵒᵖ(h) R = R Δ(h)` for all `h`, `(Δ ⊗ id) R = R₁₃ R₂₃` in `(H ⊗[k] H) ⊗[k] H` and
`(id ⊗ Δ) R = R₁₃ R₁₂` in `H ⊗[k] (H ⊗[k] H)`. -/
@[ext]
structure RMatrix (k H : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H] where
  /-- The R-matrix, a unit of `H ⊗[k] H`. -/
  R : (H ⊗[k] H)ˣ
  /-- The opposite comultiplication is the conjugate of the comultiplication by `R`. -/
  comm_comul_mul : ∀ h : H,
    Algebra.TensorProduct.comm k H H (Bialgebra.comulAlgHom k H h) * R =
      R * Bialgebra.comulAlgHom k H h
  /-- `(Δ ⊗ id) R = R₁₃ R₂₃` in `(H ⊗[k] H) ⊗[k] H`. -/
  comul_left :
    map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) (R : H ⊗[k] H) =
      map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (R : H ⊗[k] H) *
        map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (R : H ⊗[k] H)
  /-- `(id ⊗ Δ) R = R₁₃ R₁₂` in `H ⊗[k] (H ⊗[k] H)`. -/
  comul_right :
    map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) (R : H ⊗[k] H) =
      map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) (R : H ⊗[k] H) *
        map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) (R : H ⊗[k] H)

namespace RMatrix

open _root_.Algebra.TensorProduct

variable {k H H' : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [Semiring H']
  [Bialgebra k H']

/-- The opposite comultiplication is `h ↦ R Δ(h) R⁻¹`. -/
theorem comm_comul_eq (r : RMatrix k H) (h : H) :
    Algebra.TensorProduct.comm k H H (Bialgebra.comulAlgHom k H h) =
      r.R * Bialgebra.comulAlgHom k H h * ↑r.R⁻¹ := by
  rw [← r.comm_comul_mul, mul_assoc, Units.mul_inv, mul_one]

/-- The counit identity `(ε ⊗ id) R = 1`. -/
@[simp]
theorem projectRight_R (r : RMatrix k H) :
    Bialgebra.TensorProduct.projectRight (r.R : H ⊗[k] H) = 1 := by
  let ψ : H ⊗[k] H →ₐ[k] H :=
    (Bialgebra.TensorProduct.projectRight : H ⊗[k] H →ₐc[k] H).toAlgHom
  -- Apply `ψ ⊗ id` to `(Δ ⊗ id) R = R₁₃ R₂₃`: the result is `R = (1 ⊗ (ε ⊗ id) R) R`.
  have hΔ (z : H ⊗[k] H) :
      map ψ (AlgHom.id k H) (map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [ψ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₁₃ (z : H ⊗[k] H) :
      map ψ (AlgHom.id k H) (map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z) =
        includeRight (ψ z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [ψ, TensorProduct.smul_tmul']
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₂₃ (z : H ⊗[k] H) :
      map ψ (AlgHom.id k H) (map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [ψ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := congrArg (map ψ (AlgHom.id k H)) r.comul_left
  rw [hΔ, map_mul, h₁₃, h₂₃] at h
  have h₁ : includeRight (ψ r.R) = (1 : H ⊗[k] H) := r.R.isUnit.mul_eq_right.1 h.symm
  simpa [ψ] using congrArg ψ h₁

/-- The counit identity `(id ⊗ ε) R = 1`. -/
@[simp]
theorem projectLeft_R (r : RMatrix k H) :
    Bialgebra.TensorProduct.projectLeft (r.R : H ⊗[k] H) = 1 := by
  let φ : H ⊗[k] H →ₐ[k] H :=
    (Bialgebra.TensorProduct.projectLeft : H ⊗[k] H →ₐc[k] H).toAlgHom
  -- Apply `id ⊗ φ` to `(id ⊗ Δ) R = R₁₃ R₁₂`: the result is `R = ((id ⊗ ε) R ⊗ 1) R`.
  have hΔ (z : H ⊗[k] H) :
      map (AlgHom.id k H) φ (map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [φ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₁₃ (z : H ⊗[k] H) :
      map (AlgHom.id k H) φ (map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) z) =
        (includeLeft : H →ₐ[k] H ⊗[k] H) (φ z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [φ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₁₂ (z : H ⊗[k] H) :
      map (AlgHom.id k H) φ (map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [φ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := congrArg (map (AlgHom.id k H) φ) r.comul_right
  rw [hΔ, map_mul, h₁₃, h₁₂] at h
  have h₁ : (includeLeft : H →ₐ[k] H ⊗[k] H) (φ r.R) = (1 : H ⊗[k] H) :=
    r.R.isUnit.mul_eq_right.1 h.symm
  simpa [φ] using congrArg φ h₁

/-- The counit identity `(ε ⊗ id) R⁻¹ = 1`. -/
@[simp]
theorem projectRight_R_inv (r : RMatrix k H) :
    Bialgebra.TensorProduct.projectRight (↑r.R⁻¹ : H ⊗[k] H) = 1 := by
  have h := congrArg Bialgebra.TensorProduct.projectRight r.R.inv_mul
  rwa [map_mul, r.projectRight_R, mul_one, map_one] at h

/-- The counit identity `(id ⊗ ε) R⁻¹ = 1`. -/
@[simp]
theorem projectLeft_R_inv (r : RMatrix k H) :
    Bialgebra.TensorProduct.projectLeft (↑r.R⁻¹ : H ⊗[k] H) = 1 := by
  have h := congrArg Bialgebra.TensorProduct.projectLeft r.R.inv_mul
  rwa [map_mul, r.projectLeft_R, mul_one, map_one] at h

/-- `(id ⊗ Δ) R⁻¹ = R₁₂⁻¹ R₁₃⁻¹` in `H ⊗[k] (H ⊗[k] H)`. -/
theorem comul_right_inv (r : RMatrix k H) :
    map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) (↑r.R⁻¹ : H ⊗[k] H) =
      map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) (↑r.R⁻¹ : H ⊗[k] H) *
        map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) (↑r.R⁻¹ : H ⊗[k] H) := by
  let F := map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)
  let A := map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H)
  let B := map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H)
  -- Both sides are left inverses of `F R = R₁₃ R₁₂`.
  have h₁ : F ↑r.R⁻¹ * F r.R = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have hF : F r.R = A r.R * B r.R := r.comul_right
  have h₂ : B ↑r.R⁻¹ * A ↑r.R⁻¹ * F r.R = 1 := by
    rw [hF, mul_assoc, ← mul_assoc (A _),
      ← map_mul A, Units.inv_mul, map_one, one_mul, ← map_mul, Units.inv_mul, map_one]
  exact (r.R.isUnit.map F).mul_left_inj.1 (h₁.trans h₂.symm)

/-- Conjugation by `R₁₂` turns `Δ ⊗ id` into `Δᵒᵖ ⊗ id` on `H ⊗[k] H`. -/
theorem includeLeft_mul_map_comul (r : RMatrix k H) (y : H ⊗[k] H) :
    (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) r.R *
        map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) y =
      map (Algebra.TensorProduct.comm k H H).toAlgHom (AlgHom.id k H)
          (map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) y) *
        (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) r.R := by
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [map_tmul, includeLeft_apply, tmul_mul_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
      r.comm_comul_mul, one_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, mul_add, add_mul, hx, hy]

/-- The flip of the first two factors sends the leg `R₁₃` to the leg `R₂₃`. -/
private theorem map_comm_comp_map_includeLeft {A B C : Type*} [Semiring A] [Algebra k A]
    [Semiring B] [Algebra k B] [Semiring C] [Algebra k C] :
    (map (Algebra.TensorProduct.comm k A B).toAlgHom (AlgHom.id k C)).comp
        (map (includeLeft : A →ₐ[k] A ⊗[k] B) (AlgHom.id k C)) =
      map (includeRight : A →ₐ[k] B ⊗[k] A) (AlgHom.id k C) := by
  rw [← map_comp, AlgHom.comp_id, comm_comp_includeLeft]

/-- The flip of the first two factors sends the leg `R₂₃` to the leg `R₁₃`. -/
private theorem map_comm_comp_map_includeRight {A B C : Type*} [Semiring A] [Algebra k A]
    [Semiring B] [Algebra k B] [Semiring C] [Algebra k C] :
    (map (Algebra.TensorProduct.comm k A B).toAlgHom (AlgHom.id k C)).comp
        (map (includeRight : B →ₐ[k] A ⊗[k] B) (AlgHom.id k C)) =
      map (includeLeft : B →ₐ[k] B ⊗[k] A) (AlgHom.id k C) := by
  rw [← map_comp, AlgHom.comp_id, comm_comp_includeRight]

/-- The Yang-Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` in `(H ⊗[k] H) ⊗[k] H`. -/
theorem yang_baxter (r : RMatrix k H) :
    (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) r.R *
        map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) *
        map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) =
      map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) *
        map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) *
        (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) r.R := by
  rw [mul_assoc, ← r.comul_left, r.includeLeft_mul_map_comul, r.comul_left, map_mul]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (AlgHom.congr_fun map_comm_comp_map_includeLeft _)
    (AlgHom.congr_fun map_comm_comp_map_includeRight _)) rfl

variable (k H) in
/-- For a cocommutative bialgebra, `1` is an R-matrix. -/
def ofIsCocomm [Coalgebra.IsCocomm k H] : RMatrix k H where
  R := 1
  comm_comul_mul h := by
    rw [← AlgEquiv.coe_toLinearEquiv (Algebra.TensorProduct.comm k H H),
      Algebra.TensorProduct.comm_toLinearEquiv]
    simp
  comul_left := by simp
  comul_right := by simp

@[simp]
theorem ofIsCocomm_R [Coalgebra.IsCocomm k H] : (ofIsCocomm k H).R = 1 :=
  (rfl)

section Map

/-- A leg map `g ⊗ id` commutes with tensor maps when `g` does. -/
private theorem map_comp_map_of_comp_eq_left {A B C D E F : Type*} [Semiring A] [Algebra k A]
    [Semiring B] [Algebra k B] [Semiring C] [Algebra k C] [Semiring D] [Algebra k D]
    [Semiring E] [Algebra k E] [Semiring F] [Algebra k F] {φ : A →ₐ[k] B} {g : A →ₐ[k] C}
    {g' : B →ₐ[k] D} {ψ : C →ₐ[k] D} (χ : E →ₐ[k] F) (hg : ψ.comp g = g'.comp φ) :
    (map g' (AlgHom.id k F)).comp (map φ χ) = (map ψ χ).comp (map g (AlgHom.id k E)) := by
  rw [← map_comp, ← map_comp, ← hg, AlgHom.id_comp, AlgHom.comp_id]

/-- A leg map `id ⊗ g` commutes with tensor maps when `g` does. -/
private theorem map_comp_map_of_comp_eq_right {A B C D E F : Type*} [Semiring A] [Algebra k A]
    [Semiring B] [Algebra k B] [Semiring C] [Algebra k C] [Semiring D] [Algebra k D]
    [Semiring E] [Algebra k E] [Semiring F] [Algebra k F] {φ : A →ₐ[k] B} {g : A →ₐ[k] C}
    {g' : B →ₐ[k] D} {ψ : C →ₐ[k] D} (χ : E →ₐ[k] F) (hg : ψ.comp g = g'.comp φ) :
    (map (AlgHom.id k F) g').comp (map χ φ) = (map χ ψ).comp (map (AlgHom.id k E) g) := by
  rw [← map_comp, ← map_comp, ← hg, AlgHom.id_comp, AlgHom.comp_id]

variable (r : RMatrix k H) (f : H →ₐc[k] H')

/-- The comultiplication of `H'` at `f h` is `(f ⊗ f) (Δ h)`. -/
private theorem comulAlgHom_apply_map (h : H) :
    Bialgebra.comulAlgHom k H' (f h) =
      map (f : H →ₐ[k] H') (f : H →ₐ[k] H') (Bialgebra.comulAlgHom k H h) :=
  (AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom f) h).symm

private theorem comm_comul_mul_map (hf : Function.Surjective f) (h' : H') :
    Algebra.TensorProduct.comm k H' H' (Bialgebra.comulAlgHom k H' h') *
        map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R =
      map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R * Bialgebra.comulAlgHom k H' h' := by
  obtain ⟨h, rfl⟩ := hf h'
  simp only [comulAlgHom_apply_map, comm_comp_map_apply, ← map_mul, r.comm_comul_mul]

private theorem comul_left_map :
    map (Bialgebra.comulAlgHom k H') (AlgHom.id k H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) =
      map (includeLeft : H' →ₐ[k] H' ⊗[k] H') (AlgHom.id k H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) *
        map (includeRight : H' →ₐ[k] H' ⊗[k] H') (AlgHom.id k H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) := by
  -- Each leg map commutes with `f ⊗ f` up to `(f ⊗ f) ⊗ f`.
  rw [← AlgHom.comp_apply,
    map_comp_map_of_comp_eq_left (f : H →ₐ[k] H') (BialgHom.map_comp_comulAlgHom f),
    AlgHom.comp_apply, r.comul_left, map_mul]
  exact congrArg₂ (· * ·)
    (AlgHom.congr_fun
      (map_comp_map_of_comp_eq_left (f : H →ₐ[k] H') (map_comp_includeLeft _ _)) _).symm
    (AlgHom.congr_fun
      (map_comp_map_of_comp_eq_left (f : H →ₐ[k] H') (map_comp_includeRight _ _)) _).symm

private theorem comul_right_map :
    map (AlgHom.id k H') (Bialgebra.comulAlgHom k H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) =
      map (AlgHom.id k H') (includeRight : H' →ₐ[k] H' ⊗[k] H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) *
        map (AlgHom.id k H') (includeLeft : H' →ₐ[k] H' ⊗[k] H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) := by
  -- Each leg map commutes with `f ⊗ f` up to `f ⊗ (f ⊗ f)`.
  rw [← AlgHom.comp_apply,
    map_comp_map_of_comp_eq_right (f : H →ₐ[k] H') (BialgHom.map_comp_comulAlgHom f),
    AlgHom.comp_apply, r.comul_right, map_mul]
  exact congrArg₂ (· * ·)
    (AlgHom.congr_fun
      (map_comp_map_of_comp_eq_right (f : H →ₐ[k] H') (map_comp_includeRight _ _)) _).symm
    (AlgHom.congr_fun
      (map_comp_map_of_comp_eq_right (f : H →ₐ[k] H') (map_comp_includeLeft _ _)) _).symm

/-- The image `(f ⊗ f) R` of an R-matrix `R` of `H` under a surjective bialgebra morphism
`f : H →ₐc[k] H'`, as an R-matrix of `H'`. A bialgebra equivalence `e` gives
`r.map e.toBialgHom e.surjective`. -/
def map (hf : Function.Surjective f) : RMatrix k H' where
  R := Units.map
    (Algebra.TensorProduct.map (f : H →ₐ[k] H') (f : H →ₐ[k] H') : H ⊗[k] H →* H' ⊗[k] H') r.R
  comm_comul_mul := comm_comul_mul_map r f hf
  comul_left := comul_left_map r f
  comul_right := comul_right_map r f

@[simp]
theorem coe_map_R (hf : Function.Surjective f) :
    ((r.map f hf).R : H' ⊗[k] H') =
      Algebra.TensorProduct.map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R :=
  (rfl)

end Map

end RMatrix

end TauCeti
