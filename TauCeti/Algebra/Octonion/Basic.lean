/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.Algebra.Ring.Alternative.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The split octonions

The split octonions over a commutative ring `R` are realized here as **Zorn vector matrices**: an
element is a formal `2 × 2` matrix

`⟨a, b, v, w⟩ = [[a, v], [w, b]]`

with scalar diagonal `a b : R` and vector off-diagonal `v w : Fin 3 → R`, multiplied by

`[[a, v], [w, b]] * [[a', v'], [w', b']] =`
`  [[a * a' + v ⬝ᵥ w', a • v' + b' • v - w ⨯₃ w'], [a' • w + b • w' + v ⨯₃ v', b * b' + w ⬝ᵥ v']]`

using the dot and cross products of `Fin 3 → R`. This is an `8`-dimensional unital `R`-algebra
carrying the multiplicative norm `N ⟨a, b, v, w⟩ = a * b - v ⬝ᵥ w`, the determinant of the vector
matrix: it is the split Cayley algebra, the split form of the octonions. It is alternative, and the
worked examples at the end of the file exhibit an `R` — namely `ℤ` — over which it is neither
commutative nor associative; no such failure is claimed for every base ring, since over the zero
ring `Octonion R` is trivial and hence both.

Zorn's model is used rather than a Cayley--Dickson doubling of the split quaternions because the two
produce the same algebra while the vector matrices carry the norm form on their sleeve: `N` is a
determinant, and its multiplicativity reduces to Mathlib's scalar quadruple product identity
`Matrix.cross_dot_cross`.

The algebra structure, the conjugation, and the norm are stated over a commutative ring; no field,
characteristic or closedness hypothesis is needed for them. The additive and module structures
and the coordinate isomorphism need only an additive commutative monoid of coefficients. Only the
two dimension counts `TauCeti.Octonion.finrank_eq_eight` and `TauCeti.Octonion.finrank_imaginary`
ask for a base over which ranks are well behaved, and each asks for it as `StrongRankCondition` and
nothing more.

## Main definitions

* `TauCeti.Octonion`: the split octonions over `R`, as Zorn vector matrices, with their
  `NonAssocRing` and `Module R` structure and compatible scalar actions.
* `TauCeti.Octonion.conj`: octonion conjugation `⟨a, b, v, w⟩ ↦ ⟨b, a, -v, -w⟩`, an `R`-linear
  involution.
* `TauCeti.Octonion.trace` and `TauCeti.Octonion.norm`: the trace `a + b` and the norm
  `a * b - v ⬝ᵥ w` of the composition algebra.
* `TauCeti.Octonion.map`: coordinatewise transport along a coefficient ring homomorphism.
* `TauCeti.Octonion.trialityTrilinearForm`: the trace of a triple octonion product as a bundled
  trilinear form.
* `TauCeti.Octonion.imaginary`: the imaginary octonions, the kernel of the trace.
* `TauCeti.Octonion.linearEquivProdImaginary`: when `2` is invertible, the splitting
  `𝕆 ≃ R × imaginary R`, `x ↦ (½ trace x, x - ½ trace x • 1)`.

## Main results

* `TauCeti.Octonion.finrank_eq_eight`: the split octonions are `8`-dimensional.
* `TauCeti.Octonion.self_mul_conj` and `TauCeti.Octonion.conj_mul_self`:
  `x * conj x = conj x * x = N x • 1`.
* `TauCeti.Octonion.norm_mul`: the norm is **multiplicative**, so `𝕆` is a composition algebra.
* `TauCeti.Octonion.trace_mul_assoc` and `TauCeti.Octonion.trace_mul_cycle`: the trace of a
  triple product is independent of bracketing and invariant under cyclic permutation.
* `TauCeti.Octonion.polar_normQuadraticForm_mul_left` and
  `TauCeti.Octonion.polar_normQuadraticForm_mul_right`: multiplication is adjoint to multiplication
  by the conjugate for the polar form of the norm. The corresponding associated-form identities
  require that `2` be invertible.
* `TauCeti.Octonion.normQuadraticForm`: the norm, bundled as a `QuadraticForm`, so that Mathlib's
  `QuadraticMap.polar` API supplies the associated symmetric bilinear form. That form is visible
  inside the algebra as `TauCeti.Octonion.mul_conj_add_mul_conj`,
  `x * conj y + y * conj x = QuadraticMap.polar (normQuadraticForm R) x y • 1`, and it is the trace
  form of the composition algebra, `TauCeti.Octonion.trace_mul_conj`, read against a conjugate as
  `TauCeti.Octonion.polar_normQuadraticForm_conj_left` and
  `TauCeti.Octonion.polar_normQuadraticForm_conj_right`; when `2` is invertible the
  associated form is half of it, `TauCeti.Octonion.associated_normQuadraticForm_apply`.
* `TauCeti.Octonion.left_alternative`, `TauCeti.Octonion.right_alternative`,
  `TauCeti.Octonion.alternativeLaws` and `TauCeti.Octonion.flexible`: `𝕆` is **alternative** and
  **flexible**.
* `TauCeti.Octonion.conj_mul_mul` and `TauCeti.Octonion.mul_mul_conj`: multiplication by
  an octonion and its conjugate cancels to its norm, on either side, and so does multiplication
  by the conjugate of a product with it (`TauCeti.Octonion.mul_conj_mul_self` and
  `TauCeti.Octonion.conj_mul_mul_self`). Their polarizations reduce the corresponding mixed
  triple products to the polar form of the norm.
* `TauCeti.Octonion.moufang_left`, `TauCeti.Octonion.moufang_right` and
  `TauCeti.Octonion.moufang_middle`: the three **Moufang identities**.
* `TauCeti.Octonion.mul_self`: every octonion satisfies its rank-two equation
  `x * x = trace x • x - norm x • 1`.
* `TauCeti.Octonion.nondegenerate_associated_normQuadraticForm`: the symmetric bilinear form of the
  norm is nondegenerate when `2` is invertible.
* `TauCeti.Octonion.separatingLeft_polarBilin_restrict_imaginary`: so is the polar form of the norm
  on the imaginary octonions.
* `TauCeti.Octonion.forall_mul_mul_eq_iff_exists_eq_smul_one`: the nucleus of `𝕆` is the
  scalars.
* `TauCeti.Octonion.eq_zero_of_forall_smul_self_eq_smul_one`: a linear functional `f` with
  `f y • y` a multiple of `1` for every `y` vanishes.
* `TauCeti.Octonion.finrank_imaginary`: the imaginary octonions, the trace-zero subspace, are
  `7`-dimensional. The derivation algebra `Der 𝕆` is `TauCeti.derivationLieAlgebra R (Octonion R)`
  (`TauCeti/Algebra/Lie/Derivation/Basic.lean`), of rank `14` by
  `TauCeti.Octonion.finrank_derivationLieAlgebra`. Over a field in which `2` is nonzero the
  imaginary octonions are an irreducible representation of `Der 𝕆`
  (`TauCeti.Octonion.isIrreducible_imaginaryLieSubmodule`, in
  `TauCeti/Algebra/Octonion/Fundamental.lean`), so there they are its `7`-dimensional fundamental
  representation. In characteristic zero `Der 𝕆` is isomorphic to the split `LieAlgebra.g₂`
  (`TauCeti.Octonion.g₂EquivDerivationLieAlgebra`, in `TauCeti/Algebra/Octonion/G2.lean`).

## Implementation notes

Almost every identity below is proved without ever looking at a coordinate: `Octonion.ext` splits an
equation of octonions into its four entries, a file-local simp set pushes the dot and cross products
of `Fin 3 → R` through the linear combinations that make up an entry of a product and reduces the
compound products that survive by Mathlib's `Matrix.cross_dot_cross`,
`Matrix.cross_cross_eq_smul_sub_smul` and `Matrix.cross_cross_eq_smul_sub_smul'`, and `module` or
`ring` finishes. The two Moufang identities proved directly are the exception: they need relations
special to three coordinates that Mathlib does not name, so they — and the worked examples — expand
the vector entries into coordinates through `Matrix.vec3_dotProduct` and `Matrix.cross_apply`, with
a private coordinate extensionality lemma splitting an equation of octonions into its eight scalar
coordinates.

No definition here is exposed: consumers work through the projection `simp` lemmas rather than
through any definition body. The additive and module structures are transported from
`R × R × (Fin 3 → R) × (Fin 3 → R)` along the injective map to the four entries, and
`TauCeti.Octonion.linearEquivProd` packages a vector matrix as the tuple of those entries, a
linear isomorphism over any semiring acting on the coefficients; the dimension count runs through
it with `R` acting on itself.

The norm is available both as the bare map `Octonion R → R` and, through
`TauCeti.Octonion.normQuadraticForm`, as a `QuadraticForm R (Octonion R)`; the bundled form is what
gives its polarization Mathlib's bilinearity and symmetry API for free. The derivation algebra
`Der 𝕆` is
`TauCeti.derivationLieAlgebra R (Octonion R)`, built in `TauCeti/Algebra/Lie/Derivation/Basic.lean`.

## References

The model is M. Zorn, *Alternativkörper und quadratische Systeme*, Abh. Math. Sem. Univ. Hamburg 9
(1933); see also T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional
Groups*, §1.8, and J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. 39 (2002), §2.
-/

public section

namespace TauCeti

open Matrix

/-- The **split octonions** over `R`, as Zorn vector matrices: the element `⟨a, b, v, w⟩` is the
formal matrix `[[a, v], [w, b]]` with scalar diagonal and vector off-diagonal entries. -/
@[ext]
structure Octonion (R : Type*) where
  /-- The top-left, scalar entry of the vector matrix. -/
  a : R
  /-- The bottom-right, scalar entry of the vector matrix. -/
  b : R
  /-- The top-right, vector entry of the vector matrix. -/
  v : Fin 3 → R
  /-- The bottom-left, vector entry of the vector matrix. -/
  w : Fin 3 → R

namespace Octonion

variable {R S : Type*}

/-- Two vector matrices agreeing in each of their eight scalar coordinates are equal. This is the
form of extensionality the coordinate computations of the Moufang identities use; it is private,
since `Octonion.ext` is the extensionality lemma consumers want. -/
private theorem ext_coords {x y : Octonion R} (ha : x.a = y.a) (hb : x.b = y.b)
    (hv₀ : x.v 0 = y.v 0) (hv₁ : x.v 1 = y.v 1) (hv₂ : x.v 2 = y.v 2)
    (hw₀ : x.w 0 = y.w 0) (hw₁ : x.w 1 = y.w 1) (hw₂ : x.w 2 = y.w 2) : x = y := by
  refine Octonion.ext ha hb (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    exacts [hv₀, hv₁, hv₂]
  · fin_cases i
    exacts [hw₀, hw₁, hw₂]

/-! ### The additive and module structure -/

instance [Zero R] : Zero (Octonion R) := ⟨⟨0, 0, 0, 0⟩⟩

@[simp] theorem zero_a [Zero R] : (0 : Octonion R).a = 0 := (rfl)
@[simp] theorem zero_b [Zero R] : (0 : Octonion R).b = 0 := (rfl)
@[simp] theorem zero_v [Zero R] : (0 : Octonion R).v = 0 := (rfl)
@[simp] theorem zero_w [Zero R] : (0 : Octonion R).w = 0 := (rfl)

/-- The octonion with all four entries zero is `0`. -/
theorem mk_zero [Zero R] : (⟨0, 0, 0, 0⟩ : Octonion R) = 0 := (rfl)

instance [Zero R] : Inhabited (Octonion R) := ⟨0⟩

instance [Zero R] [One R] : One (Octonion R) := ⟨⟨1, 1, 0, 0⟩⟩

@[simp] theorem one_a [Zero R] [One R] : (1 : Octonion R).a = 1 := (rfl)
@[simp] theorem one_b [Zero R] [One R] : (1 : Octonion R).b = 1 := (rfl)
@[simp] theorem one_v [Zero R] [One R] : (1 : Octonion R).v = 0 := (rfl)
@[simp] theorem one_w [Zero R] [One R] : (1 : Octonion R).w = 0 := (rfl)

instance [Add R] : Add (Octonion R) :=
  ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.v + y.v, x.w + y.w⟩⟩

@[simp] theorem add_a [Add R] (x y : Octonion R) : (x + y).a = x.a + y.a := (rfl)
@[simp] theorem add_b [Add R] (x y : Octonion R) : (x + y).b = x.b + y.b := (rfl)
@[simp] theorem add_v [Add R] (x y : Octonion R) : (x + y).v = x.v + y.v := (rfl)
@[simp] theorem add_w [Add R] (x y : Octonion R) : (x + y).w = x.w + y.w := (rfl)

instance [Neg R] : Neg (Octonion R) := ⟨fun x => ⟨-x.a, -x.b, -x.v, -x.w⟩⟩

@[simp] theorem neg_a [Neg R] (x : Octonion R) : (-x).a = -x.a := (rfl)
@[simp] theorem neg_b [Neg R] (x : Octonion R) : (-x).b = -x.b := (rfl)
@[simp] theorem neg_v [Neg R] (x : Octonion R) : (-x).v = -x.v := (rfl)
@[simp] theorem neg_w [Neg R] (x : Octonion R) : (-x).w = -x.w := (rfl)

instance [Sub R] : Sub (Octonion R) :=
  ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.v - y.v, x.w - y.w⟩⟩

@[simp] theorem sub_a [Sub R] (x y : Octonion R) : (x - y).a = x.a - y.a := (rfl)
@[simp] theorem sub_b [Sub R] (x y : Octonion R) : (x - y).b = x.b - y.b := (rfl)
@[simp] theorem sub_v [Sub R] (x y : Octonion R) : (x - y).v = x.v - y.v := (rfl)
@[simp] theorem sub_w [Sub R] (x y : Octonion R) : (x - y).w = x.w - y.w := (rfl)

instance [SMul S R] : SMul S (Octonion R) :=
  ⟨fun s x => ⟨s • x.a, s • x.b, s • x.v, s • x.w⟩⟩

@[simp] theorem smul_a [SMul S R] (s : S) (x : Octonion R) : (s • x).a = s • x.a := (rfl)
@[simp] theorem smul_b [SMul S R] (s : S) (x : Octonion R) : (s • x).b = s • x.b := (rfl)
@[simp] theorem smul_v [SMul S R] (s : S) (x : Octonion R) : (s • x).v = s • x.v := (rfl)
@[simp] theorem smul_w [SMul S R] (s : S) (x : Octonion R) : (s • x).w = s • x.w := (rfl)

/-- Compatible scalar actions on coefficients induce compatible actions on octonions. -/
instance {K L : Type*} [SMul K L] [SMul L R] [SMul K R] [IsScalarTower K L R] :
    IsScalarTower K L (Octonion R) where
  smul_assoc k l x := by
    refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) <;>
      exact smul_assoc k l _

instance [AddCommMonoid R] : AddCommMonoid (Octonion R) :=
  Function.Injective.addCommMonoid (fun x : Octonion R => (x.a, x.b, x.v, x.w))
    (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp_all) rfl (fun _ _ => rfl) fun _ _ => rfl

instance [AddCommGroup R] : AddCommGroup (Octonion R) :=
  Function.Injective.addCommGroup (fun x : Octonion R => (x.a, x.b, x.v, x.w))
    (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp_all) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance [Monoid S] [AddCommMonoid R] [DistribMulAction S R] :
    DistribMulAction S (Octonion R) :=
  Function.Injective.distribMulAction
    ⟨⟨fun x : Octonion R => (x.a, x.b, x.v, x.w), rfl⟩, fun _ _ => rfl⟩
    (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp_all) fun _ _ => rfl

instance [Semiring S] [AddCommMonoid R] [Module S R] : Module S (Octonion R) :=
  Function.Injective.module S
    ⟨⟨fun x : Octonion R => (x.a, x.b, x.v, x.w), rfl⟩, fun _ _ => rfl⟩
    (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp_all) fun _ _ => rfl

instance [AddCommGroup R] [One R] : AddCommGroupWithOne (Octonion R) where
  __ := (inferInstance : AddCommGroup (Octonion R))
  one := 1

/-- The components of a vector matrix, as a linear isomorphism with the tuple of its four entries,
over any semiring acting on the coefficients. -/
def linearEquivProd (S R : Type*) [Semiring S] [AddCommMonoid R] [Module S R] :
    Octonion R ≃ₗ[S] R × R × (Fin 3 → R) × (Fin 3 → R) where
  toFun x := (x.a, x.b, x.v, x.w)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem linearEquivProd_apply [Semiring S] [AddCommMonoid R] [Module S R] (x : Octonion R) :
    linearEquivProd S R x = (x.a, x.b, x.v, x.w) := (rfl)

@[simp] theorem linearEquivProd_symm_apply [Semiring S] [AddCommMonoid R] [Module S R]
    (p : R × R × (Fin 3 → R) × (Fin 3 → R)) :
    (linearEquivProd S R).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := (rfl)

section Coordinates

variable (S) [Semiring S] [AddCommMonoid R] [Module S R]

/-- The top-left entry `x.a` of a vector matrix, as a linear map. -/
def aₗ : Octonion R →ₗ[S] R where
  toFun := a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The bottom-right entry `x.b` of a vector matrix, as a linear map. -/
def bₗ : Octonion R →ₗ[S] R where
  toFun := b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The top-right vector entry `x.v` of a vector matrix, as a linear map. -/
def vₗ : Octonion R →ₗ[S] Fin 3 → R where
  toFun := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The bottom-left vector entry `x.w` of a vector matrix, as a linear map. -/
def wₗ : Octonion R →ₗ[S] Fin 3 → R where
  toFun := w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The upper vector matrices `⟨0, 0, v, 0⟩`, as a linear map. -/
def upperₗ : (Fin 3 → R) →ₗ[S] Octonion R where
  toFun v := ⟨0, 0, v, 0⟩
  map_add' _ _ := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp
  map_smul' _ _ := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

/-- The lower vector matrices `⟨0, 0, 0, w⟩`, as a linear map. -/
def lowerₗ : (Fin 3 → R) →ₗ[S] Octonion R where
  toFun w := ⟨0, 0, 0, w⟩
  map_add' _ _ := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp
  map_smul' _ _ := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

variable {S}

@[simp] theorem aₗ_apply (x : Octonion R) : aₗ S x = x.a := (rfl)
@[simp] theorem bₗ_apply (x : Octonion R) : bₗ S x = x.b := (rfl)
@[simp] theorem vₗ_apply (x : Octonion R) : vₗ S x = x.v := (rfl)
@[simp] theorem wₗ_apply (x : Octonion R) : wₗ S x = x.w := (rfl)
@[simp] theorem upperₗ_apply (v : Fin 3 → R) : upperₗ S v = ⟨0, 0, v, 0⟩ := (rfl)
@[simp] theorem lowerₗ_apply (w : Fin 3 → R) : lowerₗ S w = ⟨0, 0, 0, w⟩ := (rfl)

end Coordinates

instance [Semiring R] : Module.Free R (Octonion R) :=
  Module.Free.of_equiv (linearEquivProd R R).symm

instance [Semiring R] : Module.Finite R (Octonion R) :=
  Module.Finite.equiv (linearEquivProd R R).symm

/-- **The split octonions are `8`-dimensional**: two scalar and two vector entries. -/
theorem finrank_eq_eight (R : Type*) [Semiring R] [StrongRankCondition R] :
    Module.finrank R (Octonion R) = 8 := by
  rw [(linearEquivProd R R).finrank_eq]
  simp

/-! ### The multiplication -/

variable [CommRing R]

/-- The Zorn vector-matrix product: the matrix product of `[[a, v], [w, b]]` and
`[[a', v'], [w', b']]`, with the vector entries paired by the dot product and corrected by a cross
product. -/
instance : Mul (Octonion R) :=
  ⟨fun x y => ⟨x.a * y.a + x.v ⬝ᵥ y.w, x.b * y.b + x.w ⬝ᵥ y.v,
    x.a • y.v + y.b • x.v - x.w ⨯₃ y.w, y.a • x.w + x.b • y.w + x.v ⨯₃ y.v⟩⟩

@[simp] theorem mul_a (x y : Octonion R) : (x * y).a = x.a * y.a + x.v ⬝ᵥ y.w := (rfl)
@[simp] theorem mul_b (x y : Octonion R) : (x * y).b = x.b * y.b + x.w ⬝ᵥ y.v := (rfl)

@[simp] theorem mul_v (x y : Octonion R) :
    (x * y).v = x.a • y.v + y.b • x.v - x.w ⨯₃ y.w := (rfl)

@[simp] theorem mul_w (x y : Octonion R) :
    (x * y).w = y.a • x.w + x.b • y.w + x.v ⨯₃ y.v := (rfl)

/-! ### Peirce products

The products of the diagonal vector matrices `⟨a, b, 0, 0⟩`, the upper vector matrices
`⟨0, 0, v, 0⟩` and the lower ones `⟨0, 0, 0, w⟩`. For the idempotent `e = ⟨1, 0, 0, 0⟩` they show
that the upper and lower vector matrices are the two off-diagonal Peirce spaces of `e`: on the
upper ones `e` acts by `1` on the left and `0` on the right, and on the lower ones the other way
round. -/

section Peirce

variable (a b : R) (v v' w w' : Fin 3 → R)

@[simp] theorem diag_mul_upper : (⟨a, b, 0, 0⟩ : Octonion R) * ⟨0, 0, v, 0⟩ = a • ⟨0, 0, v, 0⟩ := by
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem upper_mul_diag : (⟨0, 0, v, 0⟩ : Octonion R) * ⟨a, b, 0, 0⟩ = b • ⟨0, 0, v, 0⟩ := by
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem diag_mul_lower : (⟨a, b, 0, 0⟩ : Octonion R) * ⟨0, 0, 0, w⟩ = b • ⟨0, 0, 0, w⟩ := by
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem lower_mul_diag : (⟨0, 0, 0, w⟩ : Octonion R) * ⟨a, b, 0, 0⟩ = a • ⟨0, 0, 0, w⟩ := by
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem upper_mul_lower :
    (⟨0, 0, v, 0⟩ : Octonion R) * ⟨0, 0, 0, w⟩ = (v ⬝ᵥ w) • ⟨1, 0, 0, 0⟩ := by
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem lower_mul_upper :
    (⟨0, 0, 0, w⟩ : Octonion R) * ⟨0, 0, v, 0⟩ = (w ⬝ᵥ v) • ⟨0, 1, 0, 0⟩ := by
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem upper_mul_upper :
    (⟨0, 0, v, 0⟩ : Octonion R) * ⟨0, 0, v', 0⟩ = ⟨0, 0, 0, v ⨯₃ v'⟩ := by
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem lower_mul_lower :
    (⟨0, 0, 0, w⟩ : Octonion R) * ⟨0, 0, 0, w'⟩ = ⟨0, 0, -(w ⨯₃ w'), 0⟩ := by
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

end Peirce

/- The vector simp set. Dot and cross products are pushed through the linear combinations that make
up an entry of a product — the dot product by Mathlib's bilinearity `simp` lemmas, the cross product
by `LinearMap.map_add₂`, `LinearMap.map_sub₂` and `LinearMap.map_smul₂` in its first argument and by
`map_add`, `map_sub` and `map_smul` in its second — and the compound products that survive are
reduced by Mathlib's own identities: `Matrix.cross_dot_cross` for a dot product of two cross
products, and `Matrix.cross_cross_eq_smul_sub_smul` and its primed form for an iterated cross
product. What is left is a linear combination of the entries and their cross products, which
`module` closes, or a polynomial in their dot products, which `ring` closes. -/
section Vector

attribute [local simp] LinearMap.map_add₂ LinearMap.map_sub₂ LinearMap.map_smul₂
  cross_dot_cross cross_cross_eq_smul_sub_smul cross_cross_eq_smul_sub_smul'

instance : NonAssocRing (Octonion R) where
  __ := (inferInstance : AddCommGroupWithOne (Octonion R))
  left_distrib x y z := by
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [add_smul] <;> ring
  right_distrib x y z := by
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [add_smul] <;> ring
  zero_mul x := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp
  mul_zero x := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp
  one_mul x := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp
  mul_one x := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

instance : SMulCommClass R (Octonion R) (Octonion R) where
  smul_comm r x y := by
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp
    · ring
    · ring
    · module
    · module

instance : IsScalarTower R (Octonion R) (Octonion R) where
  smul_assoc r x y := by
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp
    · ring
    · ring
    · module
    · module

/-! ### Conjugation, trace and norm -/

/-- **Octonion conjugation** `⟨a, b, v, w⟩ ↦ ⟨b, a, -v, -w⟩`: it exchanges the two diagonal entries
and negates the two vector entries, so it fixes `1` and negates the imaginary part. -/
def conj : Octonion R →ₗ[R] Octonion R where
  toFun x := ⟨x.b, x.a, -x.v, -x.w⟩
  map_add' _ _ := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [add_comm]
  map_smul' _ _ := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem conj_a (x : Octonion R) : (conj x).a = x.b := (rfl)
@[simp] theorem conj_b (x : Octonion R) : (conj x).b = x.a := (rfl)
@[simp] theorem conj_v (x : Octonion R) : (conj x).v = -x.v := (rfl)
@[simp] theorem conj_w (x : Octonion R) : (conj x).w = -x.w := (rfl)

@[simp, grind =] theorem conj_conj (x : Octonion R) : conj (conj x) = x := by
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem conj_one : conj (1 : Octonion R) = 1 := by
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

/-- **Conjugation is an anti-automorphism**: it reverses products. -/
@[simp, grind =]
theorem conj_mul (x y : Octonion R) : conj (x * y) = conj y * conj x := by
  -- The two vector entries pick up the sign of `Matrix.cross_anticomm`, the two scalar entries the
  -- symmetry of the dot product. `Matrix.cross_anticomm` is used at the two entries it is needed at
  -- rather than in its `simp` orientation, which would leave the two sides with opposite argument
  -- orders.
  refine Octonion.ext ?_ ?_ ?_ ?_ <;>
    simp [-cross_anticomm, ← cross_anticomm y.v x.v, ← cross_anticomm y.w x.w, dotProduct_comm,
      mul_comm] <;> module

/-- **The trace** `⟨a, b, v, w⟩ ↦ a + b` of a vector matrix, the coefficient of the rank-two
equation `TauCeti.Octonion.mul_self`. -/
def trace : Octonion R →ₗ[R] R where
  toFun x := x.a + x.b
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp [smul_eq_mul, mul_add]

@[simp] theorem trace_apply (x : Octonion R) : trace x = x.a + x.b := (rfl)

section CoefficientMap

variable [CommRing S] {T : Type*} [CommRing T]

/-- Apply a coefficient homomorphism to all entries of a Zorn vector matrix. -/
def map (f : R →+* S) : Octonion R →+* Octonion S where
  toFun x := ⟨f x.a, f x.b, f ∘ x.v, f ∘ x.w⟩
  map_zero' := by
    refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) <;> simp
  map_one' := by
    refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) <;> simp
  map_add' x y := by
    refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) <;> simp
  map_mul' x y := by
    refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_)
    · simp [RingHom.map_dotProduct]
    · simp [RingHom.map_dotProduct]
    · fin_cases i <;> simp [cross_apply, Matrix.vecHead, Matrix.vecTail, smul_eq_mul]
    · fin_cases i <;> simp [cross_apply, Matrix.vecHead, Matrix.vecTail, smul_eq_mul]

@[simp] theorem map_a (f : R →+* S) (x : Octonion R) : (map f x).a = f x.a := (rfl)
@[simp] theorem map_b (f : R →+* S) (x : Octonion R) : (map f x).b = f x.b := (rfl)
@[simp] theorem map_v (f : R →+* S) (x : Octonion R) : (map f x).v = f ∘ x.v := (rfl)
@[simp] theorem map_w (f : R →+* S) (x : Octonion R) : (map f x).w = f ∘ x.w := (rfl)

@[simp] theorem map_id : map (RingHom.id R) = RingHom.id (Octonion R) := by
  ext x <;> rfl

@[simp] theorem map_comp (f : S →+* T) (g : R →+* S) :
    map (f.comp g) = (map f).comp (map g) := by
  ext x <;> rfl

@[simp] theorem map_smul (f : R →+* S) (r : R) (x : Octonion R) :
    map f (r • x) = f r • map f x := by
  refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) <;>
    simp [smul_eq_mul]

/-- The trace commutes with a coefficient homomorphism. Not a `simp` lemma, because
`TauCeti.Octonion.trace_apply` already takes both sides apart. -/
theorem trace_map (f : R →+* S) (x : Octonion R) : trace (map f x) = f (trace x) := by
  simp

end CoefficientMap

/-- The trace of a triple octonion product, bundled as a trilinear form. -/
def trialityTrilinearForm (R : Type*) [CommRing R] :
    Octonion R →ₗ[R] Octonion R →ₗ[R] Octonion R →ₗ[R] R := by
  let m := LinearMap.mul R (Octonion R)
  exact m.compr₂ (m.compr₂ trace)

/-- The octonion triality form evaluates as the trace of a triple product. -/
@[simp]
theorem trialityTrilinearForm_apply (R : Type*) [CommRing R]
    (x y z : Octonion R) :
    trialityTrilinearForm R x y z = trace (x * y * z) :=
  by simp [trialityTrilinearForm]

/-- The trace of `1` is `2`, not `1`: the identity vector matrix has two diagonal entries. Not a
`simp` lemma, because `TauCeti.Octonion.trace_apply` already takes its left-hand side apart. -/
theorem trace_one : trace (1 : Octonion R) = 2 := by
  simp only [trace_apply, one_a, one_b, one_add_one_eq_two]

/-- An octonion and its conjugate add up to a scalar: the trace. -/
theorem add_conj (x : Octonion R) : x + conj x = trace x • 1 := by
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [add_comm]

/-- Conjugation is reflection in the trace: `conj x = trace x • 1 - x`. -/
theorem conj_eq_trace_smul_one_sub (x : Octonion R) :
    conj x = trace x • (1 : Octonion R) - x := by
  rw [← add_conj]
  abel

/-- Conjugation preserves the trace: it only exchanges the two diagonal entries. Not a `simp`
lemma, for the same reason as `TauCeti.Octonion.trace_one`. -/
theorem trace_conj (x : Octonion R) : trace (conj x) = trace x := by
  simp [add_comm]

/-- **The trace is symmetric in a product**: `trace (x * y) = trace (y * x)`, since the two dot
products of a Zorn product are exchanged when the factors are. Not a `simp` lemma, for the same
reason as `TauCeti.Octonion.trace_one`. -/
theorem trace_mul_comm (x y : Octonion R) : trace (x * y) = trace (y * x) := by
  simp [dotProduct_comm, mul_comm]
  ring

/-- The trace of a triple octonion product is independent of its bracketing. -/
theorem trace_mul_assoc (x y z : Octonion R) : trace (x * y * z) = trace (x * (y * z)) := by
  simp only [trace_apply, mul_a, mul_b, mul_v, mul_w, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (x.w ⨯₃ y.w) z.w, dotProduct_comm (x.v ⨯₃ y.v) z.v,
    triple_product_permutation z.w x.w y.w, triple_product_permutation z.v x.v y.v]
  ring

/-- **The trace of a triple octonion product is invariant under cyclic permutation** of the
factors, `trace (x * y * z) = trace (z * x * y)`: it is symmetric in a product and independent of
bracketing. Not a `simp` lemma, since it would loop. -/
theorem trace_mul_cycle (x y z : Octonion R) : trace (x * y * z) = trace (z * x * y) := by
  rw [trace_mul_comm, trace_mul_assoc]

/-- **The norm** `⟨a, b, v, w⟩ ↦ a * b - v ⬝ᵥ w` of a vector matrix: the determinant of the matrix,
and the norm form of the composition algebra `𝕆`. -/
def norm (x : Octonion R) : R := x.a * x.b - x.v ⬝ᵥ x.w

theorem norm_def (x : Octonion R) : norm x = x.a * x.b - x.v ⬝ᵥ x.w := (rfl)

@[simp, grind =] theorem norm_one : norm (1 : Octonion R) = 1 := by simp [norm_def]

@[simp, grind =] theorem norm_zero : norm (0 : Octonion R) = 0 := by simp [norm_def]

@[simp, grind =] theorem norm_conj (x : Octonion R) : norm (conj x) = norm x := by
  simp [norm_def]; ring

/-- The norm is even: negating an octonion negates both its scalar and both its vector entries, so
each of the two products making up the norm is unchanged. -/
@[simp, grind =] theorem norm_neg (x : Octonion R) : norm (-x) = norm x := by
  simp [norm_def]

/-- The norm is homogeneous of degree two: rescaling an octonion by `r` rescales its norm by
`r ^ 2`. -/
@[simp, grind =]
theorem norm_smul (r : R) (x : Octonion R) : norm (r • x) = r ^ 2 * norm x := by
  simp [norm_def]; ring

/-- `x * conj x = N x • 1`: conjugation inverts an octonion up to its norm. -/
@[simp, grind =]
theorem self_mul_conj (x : Octonion R) : x * conj x = norm x • 1 := by
  -- The two vector entries vanish by `Matrix.cross_self`.
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [norm_def, dotProduct_comm] <;> ring

/-- `conj x * x = N x • 1`, the mirror of `TauCeti.Octonion.self_mul_conj`. -/
@[simp, grind =]
theorem conj_mul_self (x : Octonion R) : conj x * x = norm x • 1 := by
  simpa using self_mul_conj (conj x)

/-- **The rank-two equation.** Every split octonion satisfies `x² - trace x · x + N x · 1 = 0`, so
it generates a subalgebra of dimension at most `2`. -/
theorem mul_self (x : Octonion R) : x * x = trace x • x - norm x • 1 := by
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [norm_def, dotProduct_comm, add_smul]
  ring

/-- A trace-zero octonion has square zero if and only if its norm vanishes. -/
theorem mul_self_eq_zero_iff_norm_eq_zero_of_trace_eq_zero {x : Octonion R}
    (htrace : trace x = 0) : x * x = 0 ↔ norm x = 0 := by
  have hsq : x * x = -(norm x • (1 : Octonion R)) := by
    simpa only [htrace, zero_smul, zero_sub] using mul_self x
  constructor
  · intro hmul
    rw [hmul] at hsq
    simpa only [zero_a, neg_a, smul_a, one_a, smul_eq_mul, mul_one, zero_eq_neg] using
      congrArg Octonion.a hsq
  · intro hnorm
    simp only [hsq, hnorm, zero_smul, neg_zero]

/-- **The norm of a split octonion is multiplicative**, so `𝕆` is a composition algebra. -/
@[simp, grind =]
theorem norm_mul (x y : Octonion R) : norm (x * y) = norm x * norm y := by
  -- The scalar quadruple product identity `Matrix.cross_dot_cross`, a Binet--Cauchy identity, does
  -- the work: the cross-product corrections to the vector entries of a product are exactly what the
  -- two dot products of the norm need.
  simp [norm_def, dotProduct_comm]
  ring

/-! ### The norm as a quadratic form -/

/-- **The norm is a quadratic form.** Its companion is the bilinear map
`(x, y) ↦ a b' + a' b - v ⬝ᵥ w' - v' ⬝ᵥ w`, the polarization of the determinant of a vector matrix.
Packaging the norm this way makes Mathlib's `QuadraticMap.polar` API — symmetry, bilinearity in each
argument, and `QuadraticMap.polar_self` — available for the associated symmetric form, which is what
the Hermitian matrix algebras over `𝕆` are built from. -/
def normQuadraticForm (R : Type*) [CommRing R] : QuadraticForm R (Octonion R) :=
  -- `QuadraticMap.ofPolar` asks only for the two left-argument laws and derives the right-argument
  -- ones from `QuadraticMap.polar_comm`.
  QuadraticMap.ofPolar norm (fun _ _ => by simp [smul_eq_mul]; ring)
    (fun _ _ _ => by
      simp [QuadraticMap.polar, norm_def, add_dotProduct, dotProduct_add]; ring)
    (fun _ _ _ => by
      simp [QuadraticMap.polar, norm_def, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring)

@[simp] theorem normQuadraticForm_apply (x : Octonion R) : normQuadraticForm R x = norm x := (rfl)

/-- Left multiplication scales the polar norm form by the norm of the multiplying octonion. -/
theorem polar_norm_mul_left (x y z : Octonion R) :
    QuadraticMap.polar (normQuadraticForm R) (x * y) (x * z) =
      norm x * QuadraticMap.polar (normQuadraticForm R) y z := by
  simp only [QuadraticMap.polar, normQuadraticForm_apply, ← mul_add, norm_mul]
  ring

/-- The polar form of the norm, read off the entries of the two vector matrices. Stated for
`QuadraticMap.polar` rather than for `QuadraticMap.polarBilin`, which `simp` unfolds to it. Not a
`simp` lemma: the polar form and its half `QuadraticMap.associated` are the interface the Hermitian
matrix algebras are stated against, and `simp` should not take it apart into coordinates behind
their backs. -/
theorem polar_normQuadraticForm (x y : Octonion R) :
    QuadraticMap.polar (normQuadraticForm R) x y =
      x.a * y.b + y.a * x.b - x.v ⬝ᵥ y.w - y.v ⬝ᵥ x.w := by
  simp [QuadraticMap.polar, norm_def, add_dotProduct, dotProduct_add]
  ring

/-- The polar form of the norm is unchanged by conjugating both arguments: conjugation is additive
and preserves the norm. -/
theorem polar_normQuadraticForm_conj (x y : Octonion R) :
    QuadraticMap.polar (normQuadraticForm R) (conj x) (conj y) =
      QuadraticMap.polar (normQuadraticForm R) x y := by
  simp [polar_normQuadraticForm]
  ring

/-- **The polar form of the norm is the trace form** `(x, y) ↦ trace (x * conj y)`: the two
descriptions of the symmetric bilinear form of a composition algebra agree. -/
theorem trace_mul_conj (x y : Octonion R) :
    trace (x * conj y) = QuadraticMap.polar (normQuadraticForm R) x y := by
  simp [polar_normQuadraticForm, dotProduct_comm]
  ring

/-- The polar form of the norm against a conjugate in the first slot is a trace:
`polar N (conj x) y = trace (y * x)`. -/
theorem polar_normQuadraticForm_conj_left (x y : Octonion R) :
    QuadraticMap.polar (normQuadraticForm R) (conj x) y = trace (y * x) := by
  rw [← trace_mul_conj, ← conj_mul, trace_conj]

/-- The polar form of the norm against a conjugate in the second slot is a trace:
`polar N x (conj y) = trace (x * y)`. -/
theorem polar_normQuadraticForm_conj_right (x y : Octonion R) :
    QuadraticMap.polar (normQuadraticForm R) x (conj y) = trace (x * y) := by
  rw [← trace_mul_conj, conj_conj]

/-- Left multiplication by `x` is adjoint to left multiplication by `conj x` for the polar
form of the norm. This identity does not require that `2` be invertible. -/
theorem polar_normQuadraticForm_mul_left (x y z : Octonion R) :
    QuadraticMap.polar (normQuadraticForm R) (x * y) z =
      QuadraticMap.polar (normQuadraticForm R) y (conj x * z) := by
  rw [← trace_mul_conj, ← trace_mul_conj, conj_mul, conj_conj]
  calc
    trace (x * y * conj z) = trace (x * (y * conj z)) := trace_mul_assoc _ _ _
    _ = trace ((y * conj z) * x) := trace_mul_comm _ _
    _ = trace (y * (conj z * x)) := trace_mul_assoc _ _ _

/-- Right multiplication by `y` is adjoint to right multiplication by `conj y` for the polar
form of the norm. This identity does not require that `2` be invertible. -/
theorem polar_normQuadraticForm_mul_right (x y z : Octonion R) :
    QuadraticMap.polar (normQuadraticForm R) (x * y) z =
      QuadraticMap.polar (normQuadraticForm R) x (z * conj y) := by
  rw [← trace_mul_conj, ← trace_mul_conj, conj_mul, conj_conj, trace_mul_assoc]

/-- Left multiplication and conjugate left multiplication are adjoint for the associated
bilinear form of the norm when `2` is invertible. -/
theorem associated_normQuadraticForm_mul_left [Invertible (2 : R)] (x y z : Octonion R) :
    QuadraticMap.associated (normQuadraticForm R) (x * y) z =
      QuadraticMap.associated (normQuadraticForm R) y (conj x * z) := by
  simpa only [QuadraticMap.associated_apply, QuadraticMap.polar] using
    congrArg (fun t : R => ⅟(2 : Module.End R R) • t)
      (polar_normQuadraticForm_mul_left x y z)

/-- Right multiplication and conjugate right multiplication are adjoint for the associated
bilinear form of the norm when `2` is invertible. -/
theorem associated_normQuadraticForm_mul_right [Invertible (2 : R)] (x y z : Octonion R) :
    QuadraticMap.associated (normQuadraticForm R) (x * y) z =
      QuadraticMap.associated (normQuadraticForm R) x (z * conj y) := by
  simpa only [QuadraticMap.associated_apply, QuadraticMap.polar] using
    congrArg (fun t : R => ⅟(2 : Module.End R R) • t)
      (polar_normQuadraticForm_mul_right x y z)

/-- **The associated form of the norm is half the trace form** when `2` is invertible:
`QuadraticMap.associated (normQuadraticForm R) x y = ⅟2 * trace (x * conj y)`. -/
theorem associated_normQuadraticForm_apply [Invertible (2 : R)] (x y : Octonion R) :
    QuadraticMap.associated (normQuadraticForm R) x y = ⅟2 * trace (x * conj y) := by
  rw [trace_mul_conj, QuadraticMap.associated_apply, Module.End.smul_def,
    QuadraticMap.half_moduleEnd_apply_eq_half_smul, smul_eq_mul, QuadraticMap.polar]

/-- **The polar form of the norm is visible inside the algebra**: `x * conj y + y * conj x` is the
scalar `QuadraticMap.polar (normQuadraticForm R) x y · 1`. Together with
`TauCeti.Octonion.self_mul_conj`, which is the case `y = x` up to a factor of `2`, this is what
makes the symmetric form of a composition algebra an algebraic, not merely a quadratic, datum.

The mirror form `conj x * y + conj y * x` is this identity at `(conj x, conj y)`, read through
`TauCeti.Octonion.conj_conj` and `TauCeti.Octonion.polar_normQuadraticForm_conj`:
`simpa [polar_normQuadraticForm_conj] using mul_conj_add_mul_conj (conj x) (conj y)`. -/
theorem mul_conj_add_mul_conj (x y : Octonion R) :
    x * conj y + y * conj x = QuadraticMap.polar (normQuadraticForm R) x y • 1 := by
  -- `y * conj x` is the conjugate of `x * conj y`, so this is `TauCeti.Octonion.add_conj` at
  -- `x * conj y`, read through the trace form.
  have h : conj (x * conj y) = y * conj x := by rw [conj_mul, conj_conj]
  rw [← h, add_conj, trace_mul_conj]

/-! ### Alternativity -/

/-- **The split octonions are left alternative**: `x * x * y = x * (x * y)`. -/
@[simp, grind =]
theorem left_alternative (x y : Octonion R) : x * x * y = x * (x * y) := by
  -- The iterated cross products of the vector entries are expanded by
  -- `Matrix.cross_cross_eq_smul_sub_smul'`, which is exactly what the repeated dot products of the
  -- scalar entries produce.
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [dotProduct_comm, mul_comm]
  · ring
  · ring
  · module
  · module

/-- **The split octonions are right alternative**: `x * y * y = x * (y * y)`. -/
@[simp, grind =]
theorem right_alternative (x y : Octonion R) : x * y * y = x * (y * y) := by
  -- Left alternativity read through the anti-automorphism `TauCeti.Octonion.conj_mul`.
  have h : conj (conj y * conj y * conj x) = conj (conj y * (conj y * conj x)) :=
    congrArg _ (left_alternative (conj y) (conj x))
  simpa only [conj_mul, conj_conj] using h.symm

end Vector

/-! ### Conjugate cancellation and its polarization

These identities reduce nested products with a repeated octonion to a scalar norm. Their
polarizations give the mixed terms when two octonions occupy the same off-diagonal slot in
Hermitian matrix products. No inverse of the norm or characteristic assumption is needed.
-/

/-- Left multiplication by an octonion followed by its conjugate is scalar multiplication
by its norm. -/
@[simp, grind =]
theorem conj_mul_mul (x y : Octonion R) : conj x * (x * y) = norm x • y := by
  calc
    conj x * (x * y) = (conj x * x) * y := by
      simp only [conj_eq_trace_smul_one_sub, sub_mul, smul_mul_assoc, one_mul,
        left_alternative]
    _ = norm x • y := by rw [conj_mul_self, smul_mul_assoc, one_mul]

/-- Left multiplication by the conjugate followed by left multiplication by the
original octonion scales by its norm. -/
@[simp, grind =]
theorem mul_conj_mul (x y : Octonion R) : x * (conj x * y) = norm x • y := by
  simpa only [conj_conj, norm_conj] using conj_mul_mul (conj x) y

/-- Right multiplication by an octonion followed by its conjugate is scalar multiplication
by its norm. -/
@[simp, grind =]
theorem mul_mul_conj (x y : Octonion R) : x * y * conj y = norm y • x := by
  have h := congrArg conj (conj_mul_mul (conj y) (conj x))
  simpa only [conj_mul, conj_conj, _root_.map_smul, norm_conj] using h

/-- Conjugate cancellation through the conjugate of a product: `x * conj (y * x) = N x • conj y`.
Not a `simp` lemma, since `TauCeti.Octonion.conj_mul` rewrites its left-hand side. -/
theorem mul_conj_mul_self (x y : Octonion R) : x * conj (y * x) = norm x • conj y := by
  simpa only [conj_conj, norm_conj, conj_mul] using conj_mul_mul (conj x) (conj y)

/-- Conjugate cancellation through the conjugate of a product: `conj (x * y) * x = N x • conj y`.
Not a `simp` lemma, since `TauCeti.Octonion.conj_mul` rewrites its left-hand side. -/
theorem conj_mul_mul_self (x y : Octonion R) : conj (x * y) * x = norm x • conj y := by
  simpa only [conj_conj, norm_conj, conj_mul] using mul_mul_conj (conj y) (conj x)

/-- The mixed terms of left conjugate cancellation give the polar form of the norm,
without dividing by `2`. -/
theorem conj_mul_mul_add_conj_mul_mul (x y z : Octonion R) :
    conj x * (y * z) + conj y * (x * z) =
      QuadraticMap.polar (normQuadraticForm R) x y • z := by
  have h := conj_mul_mul (x + y) z
  simp only [map_add, add_mul, mul_add, conj_mul_mul] at h
  rw [QuadraticMap.polar, normQuadraticForm_apply, normQuadraticForm_apply,
    normQuadraticForm_apply, sub_smul, sub_smul]
  apply eq_sub_iff_add_eq.mpr
  apply eq_sub_iff_add_eq.mpr
  simpa only [add_assoc, add_comm, add_left_comm] using h

/-- The mixed terms of right conjugate cancellation give the polar form of the norm,
without dividing by `2`. -/
theorem mul_mul_conj_add_mul_mul_conj (x y z : Octonion R) :
    z * x * conj y + z * y * conj x =
      QuadraticMap.polar (normQuadraticForm R) x y • z := by
  have h := congrArg conj (conj_mul_mul_add_conj_mul_mul (conj x) (conj y) (conj z))
  simpa only [map_add, _root_.map_smul, conj_mul, conj_conj, polar_normQuadraticForm_conj,
    add_comm] using h

/-- Left multiplication by an octonion of invertible norm is a linear equivalence.
Its inverse is left multiplication by the conjugate scaled by the inverse norm. -/
def mulLeftEquiv (x : Octonion R) [Invertible (norm x)] : Octonion R ≃ₗ[R] Octonion R :=
  LinearEquiv.ofLinearMap (LinearMap.mulLeft R x) (⅟(norm x) • LinearMap.mulLeft R (conj x))
    (LinearMap.ext fun y ↦ by simp) (LinearMap.ext fun y ↦ by simp)

/-- The forward map of `mulLeftEquiv` multiplies on the left. -/
@[simp]
theorem mulLeftEquiv_apply (x : Octonion R) [Invertible (norm x)] (y : Octonion R) :
    mulLeftEquiv x y = x * y := (rfl)

/-- The inverse of `mulLeftEquiv` multiplies by the conjugate and divides by the norm. -/
@[simp]
theorem mulLeftEquiv_symm_apply (x : Octonion R) [Invertible (norm x)] (y : Octonion R) :
    (mulLeftEquiv x).symm y = ⅟(norm x) • (conj x * y) := (rfl)

/-! ### The Moufang identities

The two Moufang identities proved directly are the one place where the vector simp set above does
not suffice. Reducing them with it leaves obligations that hold only because the vector entries have
three coordinates and that Mathlib does not name: the vanishing of `v ⬝ᵥ u ⨯₃ w + w ⬝ᵥ u ⨯₃ v` at
the scalar entries, and a relation between a triple product and the entries themselves at the vector
entries. Both are therefore proved in coordinates: dot
products are expanded by Mathlib's `Matrix.vec3_dotProduct`, cross products by Mathlib's
`Matrix.cross_apply`. The latter rewrites `u ⨯₃ t` to a `![…]` literal, and such a literal meeting
the generic vector entries of a product fires `Matrix.sub_cons`, `Matrix.head_add` and
`Matrix.dotProduct_cons`, which re-express the coordinates as `vecHead`/`vecTail` towers; unfolding
those two definitions turns the towers back into the coordinates `u 0`, `u 1`, `u 2`, so that `ring`
sees one atom per coordinate. -/

section Coordinates

attribute [local simp] vec3_dotProduct cross_apply Matrix.vecHead Matrix.vecTail

/-- **The left Moufang identity**: `(z * x * z) * y = z * (x * (z * y))`. -/
theorem moufang_left (x y z : Octonion R) : z * x * z * y = z * (x * (z * y)) := by
  refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring

/-- **The flexible law**: `x * y * x = x * (y * x)`, so the two bracketings of `x * y * x` agree. -/
@[grind =]
theorem flexible (x y : Octonion R) : x * y * x = x * (y * x) := by
  -- The left Moufang identity at `y = 1`.
  simpa only [mul_one] using moufang_left y 1 x

/-- **The right Moufang identity**: `x * (z * y * z) = ((x * z) * y) * z`. -/
theorem moufang_right (x y z : Octonion R) : x * (z * y * z) = x * z * y * z := by
  -- The left identity read through the anti-automorphism `TauCeti.Octonion.conj_mul`, after the
  -- flexible law `TauCeti.Octonion.flexible` has put the two brackets of `z * y * z` in the shape
  -- the mirror produces.
  have h : conj (conj z * conj y * conj z * conj x) =
      conj (conj z * (conj y * (conj z * conj x))) :=
    congrArg _ (moufang_left (conj y) (conj x) (conj z))
  rw [flexible z y]
  simpa only [conj_mul, conj_conj] using h

/-- **The middle Moufang identity**: `(z * x) * (y * z) = (z * (x * y)) * z`. -/
theorem moufang_middle (x y z : Octonion R) : z * x * (y * z) = z * (x * y) * z := by
  refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring

end Coordinates

/-- `Octonion R` satisfies the left and right alternative laws. -/
theorem alternativeLaws : AlternativeLaws (Octonion R) :=
  alternativeLaws_iff.2 fun x y => ⟨left_alternative x y, right_alternative y x⟩

/-! ### Worked examples: `Octonion ℤ` is neither commutative nor associative

Alternativity is as much associativity as `𝕆` has, and the two vector entries are what break the
rest: `[[0, e₀], [0, 0]] · [[0, e₁], [0, 0]]` picks up the cross product `e₀ ⨯₃ e₁ = e₂` in its
bottom-left entry, and the opposite product picks up `e₁ ⨯₃ e₀ = -e₂`. The two examples below run
this over `ℤ`, so they witness both failures for that base ring rather than for every `R`; over the
zero ring `Octonion R` is of course commutative and associative. -/

example :
    (⟨0, 0, ![1, 0, 0], 0⟩ * ⟨0, 0, ![0, 1, 0], 0⟩ : Octonion ℤ) ≠
      ⟨0, 0, ![0, 1, 0], 0⟩ * ⟨0, 0, ![1, 0, 0], 0⟩ := fun h => by
  have h₂ := congrArg (fun x : Octonion ℤ => x.w 2) h
  -- the bottom-left entries are `e₀ ⨯₃ e₁` and `e₁ ⨯₃ e₀`, so `h₂` reads `(1 : ℤ) = -1`
  simp only [mul_w, smul_zero, add_zero, cross_apply, cons_val_one, cons_val_zero, mul_one,
    mul_zero, zero_sub, sub_zero, Pi.add_apply, Pi.zero_apply, zero_add] at h₂
  exact absurd h₂ (by decide)

example :
    (⟨0, 0, ![1, 0, 0], 0⟩ * ⟨0, 0, 0, ![1, 0, 0]⟩ : Octonion ℤ) * ⟨0, 0, ![0, 1, 0], 0⟩ ≠
      (⟨0, 0, ![1, 0, 0], 0⟩ : Octonion ℤ) *
        (⟨0, 0, 0, ![1, 0, 0]⟩ * ⟨0, 0, ![0, 1, 0], 0⟩) := fun h => by
  have h₁ := congrArg (fun x : Octonion ℤ => x.v 1) h
  -- bracketed on the left the dot product `e₀ ⬝ᵥ e₀ = 1` scales `e₁`; on the right the two cross
  -- products `e₀ ⨯₃ e₁` and `e₀ ⨯₃ (e₀ ⨯₃ e₁)` cancel it, so `h₁` reads `(1 : ℤ) = 0`
  simp only [mul_v, mul_a, mul_b, mul_w, mul_zero, mul_one, dotProduct_cons, head_cons, tail_cons,
    dotProduct_of_isEmpty, add_zero, zero_add, one_smul, zero_smul, smul_zero, Pi.sub_apply,
    Pi.zero_apply, cons_val_zero, cons_val_one] at h₁
  exact absurd h₁ (by decide)

/-! ### The imaginary octonions -/

/-- **The imaginary octonions**, the trace-zero subspace of `𝕆`. It is `7`-dimensional
(`TauCeti.Octonion.finrank_imaginary`) and, over a field in which `2` is nonzero, an irreducible
representation of `G₂ = Der 𝕆` by `TauCeti.Octonion.isIrreducible_imaginaryLieSubmodule` -- where
`Der 𝕆` is `TauCeti.derivationLieAlgebra R (Octonion R)`, of rank `14` by
`TauCeti.Octonion.finrank_derivationLieAlgebra`, and isomorphic in characteristic zero to the split
`LieAlgebra.g₂` by `TauCeti.Octonion.g₂EquivDerivationLieAlgebra`.
-/
def imaginary (R : Type*) [CommRing R] : Submodule R (Octonion R) := LinearMap.ker trace

@[simp] theorem mem_imaginary {x : Octonion R} : x ∈ imaginary R ↔ trace x = 0 :=
  LinearMap.mem_ker

/-- **Conjugation negates exactly the imaginary octonions**: `conj x = -x` if and only if `x` has
vanishing trace. Not a `simp` lemma, because `TauCeti.Octonion.mem_imaginary` already takes its
left-hand side apart. -/
theorem mem_imaginary_iff_conj_eq_neg {x : Octonion R} : x ∈ imaginary R ↔ conj x = -x := by
  simp [Octonion.ext_iff, eq_neg_iff_add_eq_zero, add_comm]

/-- The trace is a surjection onto the base ring: it already is on the scalar diagonal. -/
theorem trace_surjective : Function.Surjective (trace : Octonion R →ₗ[R] R) :=
  fun r => ⟨⟨r, 0, 0, 0⟩, by simp⟩

/-- **An imaginary octonion is orthogonal to the scalars** for the polar form of the norm, so
subtracting a multiple of `1` from `y` does not change its pairing with an imaginary `x`. -/
theorem polar_sub_smul_one_of_mem_imaginary {x : Octonion R} (hx : x ∈ imaginary R)
    (y : Octonion R) (c : R) :
    QuadraticMap.polar (normQuadraticForm R) x (y - c • 1) =
      QuadraticMap.polar (normQuadraticForm R) x y := by
  have h1 : QuadraticMap.polar (normQuadraticForm R) x 1 = 0 := by
    rw [← trace_mul_conj, conj_one, mul_one]
    exact mem_imaginary.1 hx
  simp [QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, h1]

section Splitting

variable [Invertible (2 : R)]

/-- The imaginary part `x - ½ trace x • 1` of an octonion has vanishing trace. -/
theorem sub_smul_one_mem_imaginary (x : Octonion R) :
    x - (⅟2 * trace x) • (1 : Octonion R) ∈ imaginary R := by
  rw [mem_imaginary, _root_.map_sub, _root_.map_smul, trace_one, smul_eq_mul, mul_comm (⅟2 : R),
    invOf_mul_cancel_right, sub_self]

/-- The scalar part of `c • 1 + y`, for `y` imaginary, is `c`. -/
private theorem invOf_two_mul_trace_smul_one_add (c : R) {y : Octonion R}
    (hy : y ∈ imaginary R) : ⅟2 * trace (c • (1 : Octonion R) + y) = c := by
  rw [_root_.map_add, _root_.map_smul, trace_one, mem_imaginary.1 hy, add_zero, smul_eq_mul,
    mul_comm c, invOf_mul_cancel_left]

/-- If `S` fixes the unit, the identity `T (x * y) = S x * T y` for imaginary `x` extends
to all octonions `x`. -/
theorem map_mul_of_forall_imaginary
    {T S : Octonion R →ₗ[R] Octonion R} (hS : S 1 = 1)
    (h : ∀ (x : imaginary R) (y : Octonion R), T (x * y) = S x * T y)
    (x y : Octonion R) : T (x * y) = S x * T y := by
  have he := h ⟨_, sub_smul_one_mem_imaginary x⟩ y
  simpa only [sub_mul, smul_mul_assoc, one_mul, map_sub, _root_.map_smul, hS,
    sub_left_inj] using he

/-- **The splitting `𝕆 = R · 1 ⊕ imaginary R`** when `2` is invertible: an octonion `x` goes to
its scalar part `½ trace x` and its imaginary part `x - ½ trace x • 1`. The inverse sends `(c, y)`
to `c • 1 + y`. -/
def linearEquivProdImaginary : Octonion R ≃ₗ[R] R × imaginary R where
  toFun x := (⅟2 * trace x, ⟨x - (⅟2 * trace x) • 1, sub_smul_one_mem_imaginary x⟩)
  invFun p := p.1 • 1 + p.2
  map_add' x y := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [_root_.map_add, mul_add, Prod.fst_add]
    · simp only [_root_.map_add, mul_add, add_smul, Prod.snd_add, Submodule.coe_add]
      abel
  map_smul' c x := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [_root_.map_smul, smul_eq_mul, Prod.smul_fst, RingHom.id_apply]
      ring
    · simp only [_root_.map_smul, smul_eq_mul, Prod.smul_snd, Submodule.coe_smul,
        RingHom.id_apply, smul_sub, smul_smul]
      rw [mul_left_comm]
  left_inv x := add_sub_cancel _ x
  right_inv p := by
    obtain ⟨c, y, hy⟩ := p
    refine Prod.ext (invOf_two_mul_trace_smul_one_add c hy) (Subtype.ext ?_)
    simp only [invOf_two_mul_trace_smul_one_add c hy, add_sub_cancel_left]

/-- The first component of the splitting is the scalar part `½ trace x`. -/
@[simp]
theorem linearEquivProdImaginary_apply_fst (x : Octonion R) :
    (linearEquivProdImaginary x).1 = ⅟2 * trace x := by
  simp [linearEquivProdImaginary]

/-- The second component of the splitting is the imaginary part `x - ½ trace x • 1`. -/
@[simp]
theorem coe_linearEquivProdImaginary_apply_snd (x : Octonion R) :
    ((linearEquivProdImaginary x).2 : Octonion R) = x - (⅟2 * trace x) • 1 := by
  simp [linearEquivProdImaginary]

/-- The inverse of the splitting reassembles `c • 1 + y`. -/
@[simp]
theorem linearEquivProdImaginary_symm_apply (p : R × imaginary R) :
    linearEquivProdImaginary.symm p = p.1 • (1 : Octonion R) + p.2 := by
  simp [linearEquivProdImaginary]

end Splitting

/-- The imaginary octonions are free on the entries `a`, `v`, `w`: a vanishing trace forces
`b = -a`, so `⟨a, -a, v, w⟩ ↦ (a, v, w)` is an `R`-linear isomorphism. It gives the dimension count
`TauCeti.Octonion.finrank_imaginary` and the branching of the imaginary octonions under the
long-root `SL₃`. -/
def imaginaryLinearEquivProd (R : Type*) [CommRing R] :
    imaginary R ≃ₗ[R] R × (Fin 3 → R) × (Fin 3 → R) where
  toFun x := (x.val.a, x.val.v, x.val.w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨⟨p.1, -p.1, p.2.1, p.2.2⟩, by simp⟩
  left_inv x :=
    Subtype.ext (Octonion.ext rfl (neg_eq_iff_add_eq_zero.mpr (mem_imaginary.mp x.property)) rfl
        rfl)
  right_inv _ := rfl

/-- The coordinates `(a, v, w)` of an imaginary octonion. -/
@[simp]
theorem imaginaryLinearEquivProd_apply (x : imaginary R) :
    imaginaryLinearEquivProd R x = (x.val.a, x.val.v, x.val.w) :=
  (rfl)

/-- The imaginary octonion with coordinates `(a, v, w)` is `⟨a, -a, v, w⟩`. -/
@[simp]
theorem coe_imaginaryLinearEquivProd_symm_apply (p : R × (Fin 3 → R) × (Fin 3 → R)) :
    ((imaginaryLinearEquivProd R).symm p : Octonion R) = ⟨p.1, -p.1, p.2.1, p.2.2⟩ :=
  (rfl)

/-- **The imaginary split octonions are `7`-dimensional**: a vanishing trace pins the second
diagonal entry to `b = -a`, leaving the entries `a`, `v` and `w` free. -/
theorem finrank_imaginary (R : Type*) [CommRing R] [StrongRankCondition R] :
    Module.finrank R (imaginary R) = 7 := by
  rw [(imaginaryLinearEquivProd R).finrank_eq]
  simp

/-! ### Nondegeneracy of the norm form and the nucleus -/

/-- **The symmetric bilinear form of the norm is nondegenerate** when `2` is invertible. -/
theorem nondegenerate_associated_normQuadraticForm [Invertible (2 : R)] :
    (QuadraticMap.associated (normQuadraticForm R)).Nondegenerate := by
  -- Pairing with the four kinds of basis vector of the Zorn model reads off the four entries of an
  -- octonion.
  refine (QuadraticForm.associated_isSymm R (normQuadraticForm R)).isRefl
    |>.nondegenerate_iff_separatingLeft.mpr fun x hx => ?_
  have hp (y : Octonion R) : QuadraticMap.polar (normQuadraticForm R) x y = 0 := by
    have h := hx y
    rw [associated_normQuadraticForm_apply, trace_mul_conj] at h
    rw [← mul_invOf_cancel_left' (2 : R) (QuadraticMap.polar _ x y), h, mul_zero]
  have ha := hp ⟨0, 1, 0, 0⟩
  have hb := hp ⟨1, 0, 0, 0⟩
  have hv (i : Fin 3) := hp ⟨0, 0, 0, Pi.single i 1⟩
  have hw (i : Fin 3) := hp ⟨0, 0, Pi.single i 1, 0⟩
  simp only [polar_normQuadraticForm] at ha hb hv hw
  refine Octonion.ext (by simpa using ha) (by simpa using hb) (funext fun i => ?_)
    (funext fun i => ?_)
  · simpa using hv i
  · simpa using hw i

/-- **The polar form of the norm is nondegenerate on the imaginary octonions** when `2` is
invertible: an imaginary octonion orthogonal to all imaginary octonions vanishes. -/
theorem separatingLeft_polarBilin_restrict_imaginary [Invertible (2 : R)] :
    (LinearMap.BilinForm.restrict (QuadraticMap.polarBilin (normQuadraticForm R))
      (imaginary R)).SeparatingLeft := by
  intro x hx
  refine Submodule.coe_eq_zero.1
    (nondegenerate_associated_normQuadraticForm.1 (x : Octonion R) fun y => ?_)
  -- The pairing with `y` is the pairing with its imaginary part.
  have h := hx ⟨_, sub_smul_one_mem_imaginary y⟩
  simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    QuadraticMap.polarBilin_apply_apply, polar_sub_smul_one_of_mem_imaginary x.property] at h
  rw [associated_normQuadraticForm_apply, trace_mul_conj, h, mul_zero]

/-- The polar form of the restricted norm is nondegenerate when two is invertible. -/
theorem nondegenerate_polarBilin_restrict_imaginary [Invertible (2 : R)] :
    ((normQuadraticForm R).restrict (imaginary R)).polarBilin.Nondegenerate := by
  have hB : ((normQuadraticForm R).restrict (imaginary R)).polarBilin =
      LinearMap.BilinForm.restrict (normQuadraticForm R).polarBilin (imaginary R) :=
    LinearMap.ext₂ fun x y ↦ by simp [QuadraticMap.polar]
  have hs := separatingLeft_polarBilin_restrict_imaginary (R := R)
  rw [← hB] at hs
  refine ⟨hs, fun x hx ↦ hs x fun y ↦ ?_⟩
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
    ← QuadraticMap.polarBilin_apply_apply, hx]

/-- **The nucleus of the split octonions is the scalars**: an octonion `c` associates with every
pair of octonions in the middle position, `(x c) y = x (c y)`, if and only if it is a scalar
multiple of `1`. -/
theorem forall_mul_mul_eq_iff_exists_eq_smul_one {c : Octonion R} :
    (∀ x y : Octonion R, x * c * y = x * (c * y)) ↔ ∃ r : R, c = r • 1 := by
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨r, rfl⟩ x y
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  -- Products against the vector entries already force the vector entries of `c` to vanish and its
  -- two diagonal entries to agree.
  have key (i j : Fin 3) := h ⟨0, 0, Pi.single i 1, 0⟩ ⟨0, 0, 0, Pi.single j 1⟩
  have v₀ : c.v 0 = 0 := by simpa [cross_apply] using congrArg (fun z => z.v 0) (key 1 1)
  have v₁ : c.v 1 = 0 := by simpa [cross_apply] using congrArg (fun z => z.v 1) (key 0 0)
  have v₂ : c.v 2 = 0 := by simpa [cross_apply] using congrArg (fun z => z.v 2) (key 0 0)
  have w₀ : c.w 0 = 0 := by simpa [cross_apply] using congrArg (fun z => z.w 0) (key 1 1)
  have w₁ : c.w 1 = 0 := by simpa [cross_apply] using congrArg (fun z => z.w 1) (key 0 0)
  have w₂ : c.w 2 = 0 := by simpa [cross_apply] using congrArg (fun z => z.w 2) (key 0 0)
  have hab : c.b = c.a := by
    simpa [cross_apply, vecHead, vecTail] using
      congrArg (fun z => z.w 2) (h ⟨0, 0, Pi.single 0 1, 0⟩ ⟨0, 0, Pi.single 1 1, 0⟩)
  refine ⟨c.a, Octonion.ext (by simp) (by simpa using hab) (funext fun j => ?_)
    (funext fun j => ?_)⟩
  · fin_cases j <;> simp [v₀, v₁, v₂]
  · fin_cases j <;> simp [w₀, w₁, w₂]

/-- The commutant of left multiplication by imaginary octonions consists of the scalars. -/
theorem forall_map_mul_imaginary_eq_iff
    {T : Octonion R →ₗ[R] Octonion R} :
    (∀ (x : imaginary R) (y : Octonion R), T (x * y) = x * T y) ↔
      ∃ a : R, T = a • LinearMap.id := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let e : Octonion R := ⟨1, 0, 0, 0⟩
    let u (i : Fin 3) : Octonion R := ⟨0, 0, Pi.single i 1, 0⟩
    let l (i : Fin 3) : Octonion R := ⟨0, 0, 0, Pi.single i 1⟩
    have hu (i) (y : Octonion R) : T (u i * y) = u i * T y := h ⟨u i, by simp [u]⟩ y
    have hl (i) (y : Octonion R) : T (l i * y) = l i * T y := h ⟨l i, by simp [l]⟩ y
    -- Three upper multiplications read off the second diagonal entry on the line R e.
    have upper (y : Octonion R) : u 0 * (u 1 * (u 2 * y)) = y.b • e := by
      refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [u, e, cross_apply]
    have he : T e = (T 1).b • e := by
      simpa only [upper, one_b, one_smul, hu] using hu 0 (u 1 * (u 2 * 1))
    -- The lower multiplications carry e to the complementary idempotent.
    have lower : l 0 * (l 2 * (l 1 * e)) = 1 - e := by
      refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [l, e, cross_apply]
    have h₁ : T 1 = (T 1).b • 1 := by
      have hf : T (1 - e) = (T 1).b • (1 - e) := by
        rw [← lower]
        simp only [hl, he, mul_smul_comm]
      rwa [map_sub, he, smul_sub, sub_left_inj] at hf
    -- Since e has trace one, it complements the imaginary submodule in every characteristic.
    refine ⟨(T 1).b, LinearMap.ext fun y ↦ ?_⟩
    have hy : y - trace y • e ∈ imaginary R := by
      rw [mem_imaginary, map_sub, _root_.map_smul]
      simp [e]
    have ht : T ((y - trace y • e) * 1) = (y - trace y • e) * T 1 := h ⟨_, hy⟩ 1
    rw [h₁, mul_smul_comm] at ht
    simpa only [mul_one, map_sub, _root_.map_smul, he, smul_sub, smul_comm (trace y),
      sub_left_inj, LinearMap.smul_apply, LinearMap.id_apply] using ht
  · rintro ⟨a, rfl⟩ x y
    simp [mul_smul_comm]

/-- **A linear functional `f` on `𝕆` with `f y • y` a multiple of `1` for every `y` vanishes**,
over every commutative ring: the multiples `c y` are arbitrary. Applied to
`trace (D y) • y = ⟨y, D y⟩ • 1` it shows that a derivation `D` has trace-zero values, and applied
to the transported rank-two equation `(trace (g x) - trace x) • g x = (norm (g x) - norm x) • 1` of
an automorphism `g`, that `g` preserves the trace. -/
theorem eq_zero_of_forall_smul_self_eq_smul_one {f : Octonion R →ₗ[R] R} {c : Octonion R → R}
    (h : ∀ y, f y • y = c y • 1) : f = 0 := by
  -- The two diagonal entries of the relation at the idempotent `e = ⟨1, 0, 0, 0⟩` give `f e = 0`;
  -- comparing them at `y` and at `y + e` then gives `f y = 0`.
  ext y
  set e : Octonion R := ⟨1, 0, 0, 0⟩
  have hea := congrArg Octonion.a (h e)
  have heb := congrArg Octonion.b (h e)
  have hya := congrArg Octonion.a (h y)
  have hyb := congrArg Octonion.b (h y)
  have hyea := congrArg Octonion.a (h (y + e))
  have hyeb := congrArg Octonion.b (h (y + e))
  simp only [map_add, smul_a, smul_b, add_a, add_b, one_a, one_b, smul_eq_mul, mul_one, e,
    mul_zero, add_zero] at hea heb hya hyb hyea hyeb
  rw [LinearMap.zero_apply]
  linear_combination hyea - hyeb - hya + hyb - (y.a + 1 - y.b) * hea + (y.a + 1 - y.b) * heb

end Octonion

end TauCeti
