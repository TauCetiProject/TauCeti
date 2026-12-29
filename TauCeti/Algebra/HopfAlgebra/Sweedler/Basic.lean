/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode

/-!
# Sweedler's four-dimensional Hopf algebra

`TauCeti.SweedlerH4 K` is the quaternion algebra with parameters `1, 0, 0`, as a distinct type
synonym carrying Sweedler's Hopf structure. Its generators satisfy `g² = 1`, `x² = 0`,
`xg = -gx`, and the structure maps are

* `Δg = g ⊗ g`, `Δx = x ⊗ 1 + g ⊗ x`, `εg = 1`, `εx = 0`,
* `Sg = g`, `Sx = -gx`.

`quaternionEquiv` gives access to Mathlib's quaternion coordinates, `basisOneIJK` and
`finrank_eq_four`. `generators` supplies the existing `QuaternionAlgebra.Basis` multiplication
API, and the products of `G`, `X` and `GX` are simp lemmas derived from it. There is no second
coordinate, ring, rank or multiplication implementation.
`lift` uses `QuaternionAlgebra.lift`, and the bialgebra uses `Bialgebra.ofAlgHom`: multiplicativity
is supplied by the universal property, and the coalgebra axioms are checked on `G` and `X`.

The square of the antipode is conjugation by `gUnit`; it negates the `x` and `gx` coordinates,
and the fourth power is the identity. In characteristic two its square is the identity.
For `2 ≠ 0` the square is not the identity and the algebra is noncommutative; non-cocommutativity
requires a nontrivial coefficient ring.

This presentation exhibits `H₄` as the bosonization of the exterior Hopf superalgebra
`K[x]/(x²)` on one odd primitive generator `x`: adjoining the grouplike `g`, which acts on `x` by
the parity `g x g⁻¹ = -x`, turns the super coproduct `Δx = x ⊗ 1 + 1 ⊗ x` into the ordinary
coproduct `Δx = x ⊗ 1 + g ⊗ x`. Etingof–Gelaki–Nikshych–Ostrik,
*Tensor Categories*, AMS Mathematical Surveys and Monographs 205 (2015), Example 5.5.6,
p. 100, defines Taft algebras over a field with a primitive `n`-th root of unity, `n ≥ 2`.
For `n = 2`, their skew-primitive generator corresponds to our `GX`, since
`Δ(GX) = GX ⊗ G + 1 ⊗ GX` and `G * GX * G = -GX`. The present construction works over any
commutative ring; the characteristic and nontriviality qualifications above are essential.
-/

public section

namespace TauCeti

variable (K : Type*) [CommRing K]

/-- Sweedler's algebra has the quaternion multiplication with parameters `1, 0, 0`.
The type synonym keeps its Hopf structure separate from quaternion algebras. -/
@[expose] def SweedlerH4 : Type _ := QuaternionAlgebra K 1 0 0

namespace SweedlerH4

instance : Ring (SweedlerH4 K) := inferInstanceAs (Ring (QuaternionAlgebra K 1 0 0))
instance : Algebra K (SweedlerH4 K) :=
  inferInstanceAs (Algebra K (QuaternionAlgebra K 1 0 0))
instance : Module.Free K (SweedlerH4 K) :=
  inferInstanceAs (Module.Free K (QuaternionAlgebra K 1 0 0))
instance : Module.Finite K (SweedlerH4 K) :=
  inferInstanceAs (Module.Finite K (QuaternionAlgebra K 1 0 0))

variable {K}

/-- The algebra equivalence giving access to Mathlib's quaternion coordinates, basis and rank. -/
@[expose] def quaternionEquiv : SweedlerH4 K ≃ₐ[K] QuaternionAlgebra K 1 0 0 := AlgEquiv.refl

/-- The quaternion presentation of the three Sweedler generators. -/
def generators : QuaternionAlgebra.Basis (SweedlerH4 K) (1 : K) 0 0 :=
  QuaternionAlgebra.Basis.self K

/-- The grouplike generator. -/
def G : SweedlerH4 K := generators.i
/-- The skew-primitive generator. -/
def X : SweedlerH4 K := generators.j
/-- The product of the two generators. -/
def GX : SweedlerH4 K := generators.k

@[simp] lemma generators_i : (generators (K := K)).i = G := (rfl)
@[simp] lemma generators_j : (generators (K := K)).j = X := (rfl)
@[simp] lemma generators_k : (generators (K := K)).k = GX := (rfl)

@[simp] lemma quaternionEquiv_G : quaternionEquiv (G : SweedlerH4 K) =
    (QuaternionAlgebra.Basis.self K).i := (rfl)
@[simp] lemma quaternionEquiv_X : quaternionEquiv (X : SweedlerH4 K) =
    (QuaternionAlgebra.Basis.self K).j := (rfl)
@[simp] lemma quaternionEquiv_GX : quaternionEquiv (GX : SweedlerH4 K) =
    (QuaternionAlgebra.Basis.self K).k := (rfl)

/-! ### Products of the generators -/

@[simp] lemma G_mul_G : (G : SweedlerH4 K) * G = 1 := by
  simpa using (generators (K := K)).i_mul_i
@[simp] lemma X_mul_X : (X : SweedlerH4 K) * X = 0 := by
  simpa using (generators (K := K)).j_mul_j
@[simp] lemma G_mul_X : (G : SweedlerH4 K) * X = GX := (generators (K := K)).i_mul_j
@[simp] lemma X_mul_G : (X : SweedlerH4 K) * G = -GX := by
  simpa using (generators (K := K)).j_mul_i
@[simp] lemma G_mul_GX : (G : SweedlerH4 K) * GX = X := by
  simpa using (generators (K := K)).i_mul_k
@[simp] lemma GX_mul_G : (GX : SweedlerH4 K) * G = -X := by
  simpa using (generators (K := K)).k_mul_i
@[simp] lemma X_mul_GX : (X : SweedlerH4 K) * GX = 0 := by
  simpa using (generators (K := K)).j_mul_k
@[simp] lemma GX_mul_X : (GX : SweedlerH4 K) * X = 0 := by
  simpa using (generators (K := K)).k_mul_j
@[simp] lemma GX_mul_GX : (GX : SweedlerH4 K) * GX = 0 := by
  simpa using (generators (K := K)).k_mul_k

/-- An element is the linear combination of its quaternion coordinates and the generators. -/
lemma eq_sum_basis (p : SweedlerH4 K) :
    p = (quaternionEquiv p).re • 1 + (quaternionEquiv p).imI • G +
      (quaternionEquiv p).imJ • X + (quaternionEquiv p).imK • GX := by
  apply quaternionEquiv.injective
  simp only [map_add, map_smul, map_one, quaternionEquiv_G, quaternionEquiv_X,
    quaternionEquiv_GX]
  ext <;> simp [QuaternionAlgebra.Basis.self]

/-- Algebra maps out of `H₄` are determined by the two generators, even for semiring targets. -/
@[ext] theorem algHom_ext {A : Type*} [Semiring A] [Algebra K A]
    {f h : SweedlerH4 K →ₐ[K] A} (hG : f G = h G) (hX : f X = h X) : f = h := by
  let : Ring A := Algebra.semiringToRing K
  exact QuaternionAlgebra.hom_ext (f := f) (g := h) hG hX

/-- The universal map for Sweedler's two-generator presentation, using Mathlib's lift. -/
def lift {A : Type*} [Ring A] [Algebra K A] (g x : A) (hg : g * g = 1)
    (hx : x * x = 0) (hxg : x * g = -(g * x)) : SweedlerH4 K →ₐ[K] A :=
  (QuaternionAlgebra.lift
    { i := g, j := x, k := g * x
      i_mul_i := by simpa using hg
      j_mul_j := by simpa using hx
      i_mul_j := (rfl)
      j_mul_i := by simpa using hxg }).comp quaternionEquiv.toAlgHom

@[simp] lemma lift_G {A : Type*} [Ring A] [Algebra K A] (g x : A) (hg : g * g = 1)
    (hx : x * x = 0) (hxg : x * g = -(g * x)) : lift (K := K) g x hg hx hxg G = g := by
  change algebraMap K A 0 + (1 : K) • g + (0 : K) • x + (0 : K) • (g * x) = g
  simp

@[simp] lemma lift_X {A : Type*} [Ring A] [Algebra K A] (g x : A) (hg : g * g = 1)
    (hx : x * x = 0) (hxg : x * g = -(g * x)) : lift (K := K) g x hg hx hxg X = x := by
  change algebraMap K A 0 + (0 : K) • g + (1 : K) • x + (0 : K) • (g * x) = x
  simp

@[simp] lemma lift_GX {A : Type*} [Ring A] [Algebra K A] (g x : A) (hg : g * g = 1)
    (hx : x * x = 0) (hxg : x * g = -(g * x)) : lift (K := K) g x hg hx hxg GX = g * x := by
  rw [← generators_k, ← (generators (K := K)).i_mul_j, map_mul]
  simp only [generators_i, generators_j, lift_G, lift_X]

/-- Evaluation of the universal map in Mathlib's quaternion coordinates. -/
lemma lift_apply {A : Type*} [Ring A] [Algebra K A] (g x : A) (hg : g * g = 1)
    (hx : x * x = 0) (hxg : x * g = -(g * x)) (p : SweedlerH4 K) :
    lift (K := K) g x hg hx hxg p = (quaternionEquiv p).re • 1 +
      (quaternionEquiv p).imI • g + (quaternionEquiv p).imJ • x +
        (quaternionEquiv p).imK • (g * x) := by
  conv_lhs => rw [eq_sum_basis p]
  simp only [map_add, map_smul, map_one, lift_G, lift_X, lift_GX]

open TensorProduct

/-! ### Bialgebra -/

private lemma delta_G_square :
    (G ⊗ₜ[K] G : SweedlerH4 K ⊗[K] SweedlerH4 K) * (G ⊗ₜ[K] G) = 1 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  simp only [← generators_i, QuaternionAlgebra.Basis.i_mul_i, one_smul,
    zero_smul, add_zero, Algebra.TensorProduct.one_def]

private lemma delta_X_square :
    (X ⊗ₜ[K] 1 + G ⊗ₜ[K] X : SweedlerH4 K ⊗[K] SweedlerH4 K) *
      (X ⊗ₜ[K] 1 + G ⊗ₜ[K] X) = 0 := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
            ← generators_i, ← generators_j, QuaternionAlgebra.Basis.i_mul_i,
            QuaternionAlgebra.Basis.j_mul_j, QuaternionAlgebra.Basis.i_mul_j,
            QuaternionAlgebra.Basis.j_mul_i, one_smul, zero_smul, add_zero, zero_sub,
            one_mul, mul_one, tmul_zero, zero_tmul, neg_tmul]
  module

private lemma delta_X_G :
    (X ⊗ₜ[K] 1 + G ⊗ₜ[K] X : SweedlerH4 K ⊗[K] SweedlerH4 K) * (G ⊗ₜ[K] G) =
      -((G ⊗ₜ[K] G) * (X ⊗ₜ[K] 1 + G ⊗ₜ[K] X)) := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
            ← generators_i, ← generators_j, QuaternionAlgebra.Basis.i_mul_i,
            QuaternionAlgebra.Basis.i_mul_j,
            QuaternionAlgebra.Basis.j_mul_i, one_smul, zero_smul, add_zero, zero_sub,
            one_mul, mul_one, neg_tmul, tmul_neg]
  module

/-- The Sweedler bialgebra, constructed from algebra homomorphisms. -/
noncomputable instance instBialgebra : Bialgebra K (SweedlerH4 K) := by
  let Δ : SweedlerH4 K →ₐ[K] SweedlerH4 K ⊗[K] SweedlerH4 K :=
    lift (G ⊗ₜ[K] G) (X ⊗ₜ[K] 1 + G ⊗ₜ[K] X)
      (by exact delta_G_square) (by exact delta_X_square) (by exact delta_X_G)
  let ε : SweedlerH4 K →ₐ[K] K := lift 1 0 (by simp) (by simp) (by simp)
  have hΔG : Δ G = G ⊗ₜ[K] G := by simp only [Δ, lift_G]
  have hΔX : Δ X = X ⊗ₜ[K] 1 + G ⊗ₜ[K] X := by simp only [Δ, lift_X]
  have hεG : ε G = 1 := by simp only [ε, lift_G]
  have hεX : ε X = 0 := by simp only [ε, lift_X]
  exact Bialgebra.ofAlgHom Δ ε
    (by
      apply algHom_ext <;> simp [hΔG, hΔX, tmul_add, add_tmul, Function.comp_apply,
        Algebra.TensorProduct.one_def]
      abel)
    (by apply algHom_ext <;> simp [hΔG, hΔX, hεG, hεX, Function.comp_apply])
    (by apply algHom_ext <;> simp [hΔG, hΔX, hεG, hεX, Function.comp_apply])

@[simp] lemma comul_G : Coalgebra.comul (R := K) (G : SweedlerH4 K) = G ⊗ₜ[K] G := by
  exact lift_G _ _ (by exact delta_G_square)
    (by exact delta_X_square) (by exact delta_X_G)

@[simp] lemma comul_X : Coalgebra.comul (R := K) (X : SweedlerH4 K) =
    X ⊗ₜ[K] 1 + G ⊗ₜ[K] X := by
  exact lift_X _ _ (by exact delta_G_square)
    (by exact delta_X_square) (by exact delta_X_G)

@[simp] lemma comul_GX : Coalgebra.comul (R := K) (GX : SweedlerH4 K) =
    GX ⊗ₜ[K] G + 1 ⊗ₜ[K] GX := by
  rw [← generators_k, ← (generators (K := K)).i_mul_j]
  simp only [generators_i, generators_j, Bialgebra.comul_mul, comul_G, comul_X]
  simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, ← generators_i,
    ← generators_j, QuaternionAlgebra.Basis.i_mul_i, QuaternionAlgebra.Basis.i_mul_j,
    one_smul, zero_smul, add_zero, mul_one, generators_k]

@[simp] lemma counit_G : Coalgebra.counit (R := K) (G : SweedlerH4 K) = 1 := by
  exact lift_G _ _ (by simp) (by simp) (by simp)

@[simp] lemma counit_X : Coalgebra.counit (R := K) (X : SweedlerH4 K) = 0 := by
  exact lift_X _ _ (by simp) (by simp) (by simp)

@[simp] lemma counit_GX : Coalgebra.counit (R := K) (GX : SweedlerH4 K) = 0 := by
  rw [← generators_k, ← (generators (K := K)).i_mul_j]
  simp only [generators_i, generators_j, Bialgebra.counit_mul, counit_G, counit_X, mul_zero]

/-- The comultiplication in quaternion coordinates. -/
lemma comul_apply (p : SweedlerH4 K) : Coalgebra.comul (R := K) p =
    (quaternionEquiv p).re • (1 ⊗ₜ[K] 1) + (quaternionEquiv p).imI • (G ⊗ₜ[K] G) +
      (quaternionEquiv p).imJ • (X ⊗ₜ[K] 1 + G ⊗ₜ[K] X) +
        (quaternionEquiv p).imK • (GX ⊗ₜ[K] G + 1 ⊗ₜ[K] GX) := by
  conv_lhs => rw [eq_sum_basis p]
  simp only [map_add, map_smul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    comul_G, comul_X, comul_GX]

/-- The counit in quaternion coordinates. -/
lemma counit_apply (p : SweedlerH4 K) : Coalgebra.counit (R := K) p =
    (quaternionEquiv p).re + (quaternionEquiv p).imI := by
  conv_lhs => rw [eq_sum_basis p]
  simp only [map_add, map_smul, Bialgebra.counit_one, counit_G, counit_X, counit_GX,
    smul_eq_mul, mul_one, mul_zero, add_zero]

/-! ### Hopf algebra -/

/-- The antipode of Sweedler's algebra. -/
noncomputable instance : HopfAlgebra K (SweedlerH4 K) := by
  let S : SweedlerH4 K →ₗ[K] SweedlerH4 K :=
    { toFun p := quaternionEquiv.symm
        ⟨(quaternionEquiv p).re, (quaternionEquiv p).imI,
          (quaternionEquiv p).imK, -(quaternionEquiv p).imJ⟩
      map_add' := fun p q ↦ by
        apply quaternionEquiv.injective
        ext <;> simp [add_comm]
      map_smul' := fun r p ↦ by
        apply quaternionEquiv.injective
        ext <;> simp }
  have hS1 : S (1 : SweedlerH4 K) = 1 := by
    apply quaternionEquiv.injective
    ext <;> simp [S]
  have hSG : S (G : SweedlerH4 K) = G := by
    apply quaternionEquiv.injective
    ext <;> simp [S, QuaternionAlgebra.Basis.self]
  have hSX : S (X : SweedlerH4 K) = -GX := by
    apply quaternionEquiv.injective
    ext <;> simp [S, QuaternionAlgebra.Basis.self]
  have hSGX : S (GX : SweedlerH4 K) = X := by
    apply quaternionEquiv.injective
    ext <;> simp [S, QuaternionAlgebra.Basis.self]
  exact
    { antipode := S
      mul_antipode_rTensor_comul := by
        apply LinearMap.ext
        intro p
        rw [eq_sum_basis p]
        simp only [LinearMap.coe_comp, Function.comp_apply,
          comul_G, comul_X, comul_GX, Bialgebra.comul_one, counit_G, counit_X, counit_GX,
          Bialgebra.counit_one, map_add, map_smul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
          hS1, hSG, hSX, hSGX]
        simp [hS1, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
          ← generators_i, ← generators_j, ← generators_k]
      mul_antipode_lTensor_comul := by
        apply LinearMap.ext
        intro p
        rw [eq_sum_basis p]
        simp only [LinearMap.coe_comp, Function.comp_apply,
          comul_G, comul_X, comul_GX, Bialgebra.comul_one, counit_G, counit_X, counit_GX,
          Bialgebra.counit_one, map_add, map_smul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
          hS1, hSG, hSX, hSGX]
        simp [hS1, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
          ← generators_i, ← generators_j, ← generators_k] }

/-- The antipode in Mathlib's quaternion coordinates. -/
lemma antipode_apply (p : SweedlerH4 K) : HopfAlgebra.antipode K p =
    quaternionEquiv.symm ⟨(quaternionEquiv p).re, (quaternionEquiv p).imI,
      (quaternionEquiv p).imK, -(quaternionEquiv p).imJ⟩ := (rfl)

/-- The grouplike generator as a unit, equal to its inverse. -/
def gUnit : (SweedlerH4 K)ˣ :=
  ⟨G, G, G_mul_G, G_mul_G⟩

@[simp] lemma val_gUnit : ((gUnit : (SweedlerH4 K)ˣ) : SweedlerH4 K) = G := (rfl)
@[simp] lemma val_inv_gUnit : ((gUnit⁻¹ : (SweedlerH4 K)ˣ) : SweedlerH4 K) = G := (rfl)

@[simp] lemma antipode_G : HopfAlgebra.antipode K (G : SweedlerH4 K) = G := by
  apply quaternionEquiv.injective
  simp [antipode_apply, QuaternionAlgebra.Basis.self]

@[simp] lemma antipode_X : HopfAlgebra.antipode K (X : SweedlerH4 K) = -GX := by
  apply quaternionEquiv.injective
  simp [antipode_apply, QuaternionAlgebra.Basis.self]

@[simp] lemma antipode_GX : HopfAlgebra.antipode K (GX : SweedlerH4 K) = X := by
  apply quaternionEquiv.injective
  simp [antipode_apply, QuaternionAlgebra.Basis.self]

/-- The square of the antipode negates both skew-primitive coordinates. -/
@[simp] lemma antipode_antipode_apply (p : SweedlerH4 K) :
    quaternionEquiv (HopfAlgebra.antipode K (HopfAlgebra.antipode K p)) =
      ⟨(quaternionEquiv p).re, (quaternionEquiv p).imI,
        -(quaternionEquiv p).imJ, -(quaternionEquiv p).imK⟩ := by
  simp [antipode_apply]

/-- The fourth power of the antipode is the identity. -/
@[simp] lemma antipode_four_apply (p : SweedlerH4 K) :
    HopfAlgebra.antipode K (HopfAlgebra.antipode K
      (HopfAlgebra.antipode K (HopfAlgebra.antipode K p))) = p := by
  apply quaternionEquiv.injective
  simp [antipode_apply]

/-- The square of the antipode is conjugation by the grouplike generator. -/
theorem antipode_antipode (p : SweedlerH4 K) :
    HopfAlgebra.antipode K (HopfAlgebra.antipode K p) = G * p * G := by
  apply quaternionEquiv.injective
  ext <;> simp [antipode_apply, QuaternionAlgebra.Basis.self]

/-- The antipode is bijective because its square is inner. -/
theorem antipode_bijective :
    Function.Bijective (HopfAlgebra.antipode K : SweedlerH4 K →ₗ[K] SweedlerH4 K) := by
  apply HopfAlgebra.antipode_bijective_of_antipode_antipode (g := gUnit (K := K))
  intro p
  simpa only [val_gUnit, val_inv_gUnit] using antipode_antipode p

end SweedlerH4
end TauCeti
