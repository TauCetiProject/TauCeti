/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Presentation
public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.Algebra.Basic
import TauCeti.Algebra.Star.Free
import TauCeti.LinearAlgebra.Span.GroupAction

/-!
# The quantized enveloping algebra of a Cartan datum

Given a symmetrizable Cartan datum `D : CartanDatum ι X Y` (`TauCeti.CartanDatum`) and `q` in a
field `K`, this file defines `TauCeti.QuantizedEnvelopingAlgebra D q` by generators `Eᵢ`, `Fᵢ`
(`i : ι`) and `K_y` (`y : Y`) subject to:
* `K_0 = 1` and `K_y K_z = K_(y + z)`;
* `K_y Eᵢ K_(-y) = q^⟨αᵢ, y⟩ Eᵢ` and `K_y Fᵢ K_(-y) = q^(-⟨αᵢ, y⟩) Fᵢ`;
* `Eᵢ Fⱼ - Fⱼ Eᵢ = δᵢⱼ (Kᵢ - Kᵢ⁻¹) / (qᵢ - qᵢ⁻¹)` with `qᵢ = q^(dᵢ)` and `Kᵢ = K_(dᵢ hᵢ)`;
* `x(E) = 0` and `x(F) = 0` for every `x` in the radical `J` of Lusztig's form on the free algebra
  `T = K⟨θᵢ⟩` (`TauCeti.halfRadical`), for the bicharacter `χ i j = qᵢ^(aᵢⱼ)`
  (`TauCeti.cartanBraiding`).

So `θᵢ ↦ Eᵢ` and `θᵢ ↦ Fᵢ` define algebra maps from Lusztig's algebra `f = T / J` (`TauCeti.Half`)
to the quantized enveloping algebra. In Lusztig's definition, the radical gives the relations.
When each `qᵢ` is nonzero and has no positive power equal to one, the quantum Serre elements
generate `J`, yielding the Drinfeld–Jimbo presentation
(`TauCeti.QuantizedEnvelopingAlgebra.serrePresentationEquiv`).

Including `K_y` for every `y ∈ Y` retains central directions (`⟨αᵢ, c⟩ = 0` for all `i`) and
intermediate lattices, without finiteness or freeness assumptions on `ι`, `X`, `Y`.
The quotient is defined for every `q : K` (forcing `Eᵢ = Fᵢ = 0` at `q = 0`).

## Main definitions and results

* `TauCeti.QuantizedEnvelopingAlgebra`: the quantized enveloping algebra, on the generator
  alphabet `TauCeti.QuantizedEnvelopingAlgebra.Generator`.
* `TauCeti.IsGenericQuantumParameter.pow_symmetrizer_sq_ne_one`: `qᵢ² ≠ 1` for generic `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.e`, `f`, `k`, `simpleK`, `simpleKInv`, `normalizedE`,
  `normalizedF`, `kUnitsHom`: generators, normalized root operators, and toral units.
* `TauCeti.QuantizedEnvelopingAlgebra.positiveHalf`, `negativeHalf`, `torusAlgHom`: the algebra
  maps from `f`, `θᵢ ↦ Eᵢ` and `θᵢ ↦ Fᵢ`, and from the group algebra `K[Y]`, `e_y ↦ K_y`.
* `TauCeti.QuantizedEnvelopingAlgebra.conjK`: conjugation by `K_y`, as an algebra automorphism.
* `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_e_succ_mul_f_sub`: the rank-one
  commutator `[Eᵢ^(m+1), Fᵢ] = Eᵢ^(m) (qᵢ^m Kᵢ - qᵢ^(-m) Kᵢ⁻¹) / (qᵢ - qᵢ⁻¹)`, and
  `TauCeti.QuantizedEnvelopingAlgebra.e_mul_f_pow_succ_sub`:
  `[Eᵢ, Fᵢⁿ⁺¹] = [n + 1]ᵢ Fᵢⁿ (qᵢ^(-n) Kᵢ - qᵢ^n Kᵢ⁻¹) / (qᵢ - qᵢ⁻¹)`.
* `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_e_mul_quantumDividedPower_f_of_ne`: the
  divided powers of `Eᵢ` and `Fⱼ` commute for `i ≠ j`.
* `TauCeti.QuantizedEnvelopingAlgebra.GeneratorTuple`, `lift`, `liftEquiv`, `hom_ext`, `induction`:
  universal property and generator induction; `GeneratorTuple` extends the tuples of the algebra
  without Serre relations by the vanishing of `J` in both halves.
* `Submodule.smul_mem_of_quantizedEnvelopingAlgebra_generators`: a subspace of a module that is
  stable under the generators is stable under the algebra. For the span of a set `s` it is enough
  that they map `s` into the span: `TauCeti.QuantizedEnvelopingAlgebra.smul_mem_span_of_generators`.
* `TauCeti.QuantizedEnvelopingAlgebra.ofWithoutSerre`: the quotient map from the algebra without
  Serre relations, `TauCeti.QuantizedEnvelopingAlgebra.WithoutSerre`, through which the torus and
  mixed relations and the toral commutation rules are transported.
* `TauCeti.QuantizedEnvelopingAlgebra.rescale`, `chevalleyInvolution`, `reverseOpEquiv`, `map`:
  diagonal rescaling, Chevalley involution, word reversal, and maps along `CartanDatum.Hom`;
  `TauCeti.QuantizedEnvelopingAlgebra.conjK_eq_rescale`: conjugation by `K_y` is a rescaling;
  `TauCeti.QuantizedEnvelopingAlgebra.reverse` is word reversal as a linear automorphism of `U`.
* `TauCeti.QuantizedEnvelopingAlgebra.rescaleHom`: the diagonal rescalings as a homomorphism from
  the group of families of units.
* `TauCeti.QuantizedEnvelopingAlgebra.halfEquiv`: the isomorphism of half algebras along
  `CartanDatum.Hom`, compatible with `map` by `map_negativeHalf` and `map_positiveHalf`.
* `TauCeti.QuantizedEnvelopingAlgebra.k_mul_positiveHalf`, `positiveHalf_mul_k`,
  `k_mul_negativeHalf`, `negativeHalf_mul_k`: moving `K_y` past an element of the positive or the
  negative half.
* `TauCeti.QuantizedEnvelopingAlgebra.reverse_chevalleyInvolution`: word reversal commutes with the
  Chevalley involution.

The opposite-algebra construction of reversal follows the pattern of
`TauCeti.KLR.QuiverHeckeAlgebra.reverseOpEquiv`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, §3.1.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996, Ch. 4.
* S. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of unity*,
  Commun. Contemp. Math. 18 (2016), 1550040 (arXiv:1406.0865), Definition 3.2.
-/

public section

open Finset

namespace TauCeti

/-- For generic `q`, no `qᵢ²` is `1`. -/
theorem IsGenericQuantumParameter.pow_symmetrizer_sq_ne_one {ι X Y K : Type*} [AddCommGroup X]
    [AddCommGroup Y] [Field K] {D : CartanDatum ι X Y} {q : K} (hq : IsGenericQuantumParameter q)
    (i : ι) : (q ^ D.symmetrizer i) ^ 2 ≠ 1 :=
  (hq.pow (D.symmetrizer_pos i)).pow_ne_one two_pos

/-- The quantized enveloping algebra `U_q(D)` of a symmetrizable Cartan datum
`D : CartanDatum ι X Y` at the parameter `q : K`: the quotient of the free algebra on the `Eᵢ`,
`Fᵢ`, `K_y` by the torus and mixed relations and by the radical of Lusztig's form in both halves. -/
def QuantizedEnvelopingAlgebra {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
    [DecidableEq ι] (D : CartanDatum ι X Y) (q : K) : Type _ :=
  RingQuot (QuantizedEnvelopingAlgebra.PresentationRelation D q (halfRadical (cartanBraiding D q)))

namespace QuantizedEnvelopingAlgebra

section Presentation

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

noncomputable instance : Ring (QuantizedEnvelopingAlgebra D q) :=
  inferInstanceAs (Ring (RingQuot (PresentationRelation D q (halfRadical (cartanBraiding D q)))))
/-- `QuantizedEnvelopingAlgebra D q` is an algebra over every commutative semiring `R` acting on
`K`, for instance over `ℤ[v, v⁻¹]` when `K` is a field of fractions of it; for `R = K` this is the
`K`-algebra structure of the quotient. -/
noncomputable instance {R : Type*} [CommSemiring R] [Algebra R K] :
    Algebra R (QuantizedEnvelopingAlgebra D q) :=
  inferInstanceAs
    (Algebra R (RingQuot (PresentationRelation D q (halfRadical (cartanBraiding D q)))))
instance {R : Type*} [CommSemiring R] [Algebra R K] :
    IsScalarTower R K (QuantizedEnvelopingAlgebra D q) :=
  inferInstanceAs
    (IsScalarTower R K (RingQuot (PresentationRelation D q (halfRadical (cartanBraiding D q)))))
noncomputable instance : Inhabited (QuantizedEnvelopingAlgebra D q) := ⟨0⟩

/-- The quotient algebra map from the free algebra onto `QuantizedEnvelopingAlgebra D q`. -/
noncomputable def mkAlgHom : FreeAlgebra K (Generator ι Y) →ₐ[K] QuantizedEnvelopingAlgebra D q :=
  RingQuot.mkAlgHom K (PresentationRelation D q (halfRadical (cartanBraiding D q)))
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom D q) :=
  RingQuot.mkAlgHom_surjective K (PresentationRelation D q (halfRadical (cartanBraiding D q)))

/-- The image in `QuantizedEnvelopingAlgebra D q` of a generator in `Generator ι Y`. -/
noncomputable def generator (g : Generator ι Y) : QuantizedEnvelopingAlgebra D q :=
  mkAlgHom D q (FreeAlgebra.ι K g)
@[simp] theorem mkAlgHom_ι (g : Generator ι Y) :
    mkAlgHom D q (FreeAlgebra.ι K g) = generator D q g := (rfl)

/-- The raising generator `Eᵢ` of `QuantizedEnvelopingAlgebra D q`. -/
noncomputable def e (i : ι) : QuantizedEnvelopingAlgebra D q := generator D q (.e i)
/-- The lowering generator `Fᵢ` of `QuantizedEnvelopingAlgebra D q`. -/
noncomputable def f (i : ι) : QuantizedEnvelopingAlgebra D q := generator D q (.f i)
/-- The toral generator `K_y` (`y ∈ Y`) of `QuantizedEnvelopingAlgebra D q`. -/
noncomputable def k (y : Y) : QuantizedEnvelopingAlgebra D q := generator D q (.k y)
/-- The simple toral generator `Kᵢ = K_(dᵢ hᵢ)`. -/
noncomputable def simpleK (i : ι) : QuantizedEnvelopingAlgebra D q := k D q (D.simpleTorus i)
/-- The inverse simple toral generator `Kᵢ⁻¹ = K_(-dᵢ hᵢ)`. -/
noncomputable def simpleKInv (i : ι) : QuantizedEnvelopingAlgebra D q := k D q (-D.simpleTorus i)
/-- The normalized raising operator `eᵢ = Kᵢ⁻¹ Eᵢ`. -/
noncomputable def normalizedE (i : ι) : QuantizedEnvelopingAlgebra D q :=
  simpleKInv D q i * e D q i
/-- The normalized lowering operator `fᵢ = Fᵢ Kᵢ`. -/
noncomputable def normalizedF (i : ι) : QuantizedEnvelopingAlgebra D q :=
  f D q i * simpleK D q i

theorem e_def (i : ι) : e D q i = generator D q (.e i) := (rfl)
theorem f_def (i : ι) : f D q i = generator D q (.f i) := (rfl)
theorem k_def (y : Y) : k D q y = generator D q (.k y) := (rfl)
theorem simpleK_def (i : ι) : simpleK D q i = k D q (D.simpleTorus i) := (rfl)
theorem simpleKInv_def (i : ι) : simpleKInv D q i = k D q (-D.simpleTorus i) := (rfl)
theorem normalizedE_def (i : ι) : normalizedE D q i = simpleKInv D q i * e D q i := (rfl)
theorem normalizedF_def (i : ι) : normalizedF D q i = f D q i * simpleK D q i := (rfl)
@[simp] theorem generator_e (i : ι) : generator D q (.e i) = e D q i := (rfl)
@[simp] theorem generator_f (i : ι) : generator D q (.f i) = f D q i := (rfl)
@[simp] theorem generator_k (y : Y) : generator D q (.k y) = k D q y := (rfl)

section Cast

variable {q₁ q₂ : K} (h : q₁ = q₂)

/-- Transporting along an equality of parameters sends `Eᵢ` to `Eᵢ`. -/
theorem cast_e (i : ι) :
    AlgEquiv.cast (R := K) (A := QuantizedEnvelopingAlgebra D) h (e D q₁ i) = e D q₂ i := by
  subst h
  rfl

/-- Transporting along an equality of parameters sends `Fᵢ` to `Fᵢ`. -/
theorem cast_f (i : ι) :
    AlgEquiv.cast (R := K) (A := QuantizedEnvelopingAlgebra D) h (f D q₁ i) = f D q₂ i := by
  subst h
  rfl

/-- Transporting along an equality of parameters sends `K_y` to `K_y`. -/
theorem cast_k (y : Y) :
    AlgEquiv.cast (R := K) (A := QuantizedEnvelopingAlgebra D) h (k D q₁ y) = k D q₂ y := by
  subst h
  rfl

end Cast

/-! ### The quotient map from the algebra without Serre relations -/

/-- The quotient map `U' → U` from the algebra without Serre relations
(`TauCeti.QuantizedEnvelopingAlgebra.WithoutSerre`), imposing the radical of Lusztig's form on both
halves. -/
noncomputable def ofWithoutSerre : WithoutSerre D q →ₐ[K] QuantizedEnvelopingAlgebra D q :=
  PresentationRelation.quotientMap D q (halfRadical (cartanBraiding D q))

theorem ofWithoutSerre_comp_mkAlgHom :
    (ofWithoutSerre D q).comp (WithoutSerre.mkAlgHom D q) = mkAlgHom D q :=
  AlgHom.ext fun x => PresentationRelation.quotientMap_mkAlgHom D q _ x

@[simp] theorem ofWithoutSerre_e (i : ι) : ofWithoutSerre D q (WithoutSerre.e D q i) = e D q i := by
  simpa only [AlgHom.comp_apply, WithoutSerre.mkAlgHom_ι_e, mkAlgHom_ι, generator_e] using
    DFunLike.congr_fun (ofWithoutSerre_comp_mkAlgHom D q) (FreeAlgebra.ι K (.e i))
@[simp] theorem ofWithoutSerre_f (i : ι) : ofWithoutSerre D q (WithoutSerre.f D q i) = f D q i := by
  simpa only [AlgHom.comp_apply, WithoutSerre.mkAlgHom_ι_f, mkAlgHom_ι, generator_f] using
    DFunLike.congr_fun (ofWithoutSerre_comp_mkAlgHom D q) (FreeAlgebra.ι K (.f i))
@[simp] theorem ofWithoutSerre_k (y : Y) : ofWithoutSerre D q (WithoutSerre.k D q y) = k D q y := by
  simpa only [AlgHom.comp_apply, WithoutSerre.mkAlgHom_ι_k, mkAlgHom_ι, generator_k] using
    DFunLike.congr_fun (ofWithoutSerre_comp_mkAlgHom D q) (FreeAlgebra.ι K (.k y))

theorem ofWithoutSerre_surjective : Function.Surjective (ofWithoutSerre D q) :=
  PresentationRelation.quotientMap_surjective D q (halfRadical (cartanBraiding D q))

/-- The kernel of the quotient map from the algebra with only the torus and mixed relations
is generated by both images of the radical of Lusztig's form. -/
theorem ker_ofWithoutSerre :
    TwoSidedIdeal.ker (ofWithoutSerre D q) =
      PresentationRelation.relationsIdeal D q (halfRadical (cartanBraiding D q)) :=
  PresentationRelation.ker_quotientMap D q (halfRadical (cartanBraiding D q))

/-- The kernel of the map from the algebra with only the torus and mixed relations is the
two-sided ideal generated by the two images of the radical of Lusztig's form. -/
theorem ker_ofWithoutSerre_eq_span :
    TwoSidedIdeal.ker (ofWithoutSerre D q) =
      TwoSidedIdeal.span
        (WithoutSerre.negativeAlgHom D q '' halfIdeal (cartanBraiding D q)
          (cartanBraiding_symm D q) ∪
          WithoutSerre.positiveAlgHom D q '' halfIdeal (cartanBraiding D q)
            (cartanBraiding_symm D q)) := by
  have hJ : (halfIdeal (cartanBraiding D q) (cartanBraiding_symm D q) : Set (FreeAlgebra K ι)) =
      halfRadical (cartanBraiding D q) :=
    Set.ext fun _ => mem_halfIdeal _ _
  rw [ker_ofWithoutSerre, PresentationRelation.relationsIdeal_def, hJ]

/-! ### Toral group structure -/

@[simp] theorem k_zero : k D q 0 = 1 := by
  simpa only [map_one, ofWithoutSerre_k] using
    congrArg (ofWithoutSerre D q) (WithoutSerre.k_zero D q)
@[simp] theorem k_mul_k (y z : Y) : k D q y * k D q z = k D q (y + z) := by
  simpa only [map_mul, ofWithoutSerre_k] using
    congrArg (ofWithoutSerre D q) (WithoutSerre.k_mul_k D q y z)
@[simp] theorem k_mul_k_assoc (y z : Y) (x : QuantizedEnvelopingAlgebra D q) :
    k D q y * (k D q z * x) = k D q (y + z) * x := by rw [← mul_assoc, k_mul_k]
theorem k_add (y z : Y) : k D q (y + z) = k D q y * k D q z := (k_mul_k D q y z).symm
theorem k_mul_k_neg (y : Y) : k D q y * k D q (-y) = 1 := by simp
theorem k_neg_mul_k (y : Y) : k D q (-y) * k D q y = 1 := by simp

/-- Any two toral generators commute. -/
theorem commute_k_k (y z : Y) : Commute (k D q y) (k D q z) := by
  rw [Commute, SemiconjBy, k_mul_k, k_mul_k, add_comm]

@[simp] theorem simpleK_mul_simpleKInv (i : ι) : simpleK D q i * simpleKInv D q i = 1 := by
  simp [simpleK_def, simpleKInv_def]
@[simp] theorem simpleKInv_mul_simpleK (i : ι) : simpleKInv D q i * simpleK D q i = 1 := by
  simp [simpleK_def, simpleKInv_def]
@[simp] theorem simpleK_mul_simpleKInv_assoc (i : ι) (x : QuantizedEnvelopingAlgebra D q) :
    simpleK D q i * (simpleKInv D q i * x) = x := by
  rw [← mul_assoc, simpleK_mul_simpleKInv, one_mul]
@[simp] theorem simpleKInv_mul_simpleK_assoc (i : ι) (x : QuantizedEnvelopingAlgebra D q) :
    simpleKInv D q i * (simpleK D q i * x) = x := by
  rw [← mul_assoc, simpleKInv_mul_simpleK, one_mul]

/-- The group homomorphism `Multiplicative Y →* (QuantizedEnvelopingAlgebra D q)ˣ` sending
`ofAdd y` to the unit `K_y` with inverse `K_(-y)`. -/
noncomputable def kUnitsHom : Multiplicative Y →* (QuantizedEnvelopingAlgebra D q)ˣ :=
  (Units.map (ofWithoutSerre D q).toMonoidHom).comp (WithoutSerre.kUnitsHom D q)

@[simp] theorem val_kUnitsHom (y : Y) :
    ((kUnitsHom D q (.ofAdd y) : (QuantizedEnvelopingAlgebra D q)ˣ) :
      QuantizedEnvelopingAlgebra D q) = k D q y := by
  simp [kUnitsHom]
@[simp] theorem val_inv_kUnitsHom (y : Y) :
    (((kUnitsHom D q (.ofAdd y))⁻¹ : (QuantizedEnvelopingAlgebra D q)ˣ) :
      QuantizedEnvelopingAlgebra D q) = k D q (-y) := by
  simp [kUnitsHom]
theorem isUnit_k (y : Y) : IsUnit (k D q y) := ⟨kUnitsHom D q (.ofAdd y), val_kUnitsHom D q y⟩
@[simp] theorem k_pow (y : Y) (n : ℕ) : k D q y ^ n = k D q (n • y) := by
  have h := congrArg Units.val ((kUnitsHom D q).map_pow (.ofAdd y) n)
  simpa only [Units.val_pow_eq_pow_val, val_kUnitsHom, ← ofAdd_nsmul] using h.symm
theorem kUnitsHom_zpow (y : Y) (n : ℤ) :
    kUnitsHom D q (.ofAdd y) ^ n = kUnitsHom D q (.ofAdd (n • y)) := by
  rw [← map_zpow, ofAdd_zsmul]
theorem simpleK_pow (i : ι) (n : ℕ) : simpleK D q i ^ n = k D q (n • D.simpleTorus i) := by
  rw [simpleK_def, k_pow]
theorem simpleKInv_pow (i : ι) (n : ℕ) :
    simpleKInv D q i ^ n = k D q (-(n • D.simpleTorus i)) := by rw [simpleKInv_def, k_pow, smul_neg]

/-! ### Toral conjugation and commutation -/

theorem k_mul_e_mul_k_neg (y : Y) (i : ι) :
    k D q y * e D q i * k D q (-y) = q ^ D.pairing (D.root i) y • e D q i := by
  simpa using congrArg (ofWithoutSerre D q) (WithoutSerre.k_mul_e_mul_k_neg D q y i)
theorem k_mul_f_mul_k_neg (y : Y) (i : ι) :
    k D q y * f D q i * k D q (-y) = q ^ (-D.pairing (D.root i) y) • f D q i := by
  simpa using congrArg (ofWithoutSerre D q) (WithoutSerre.k_mul_f_mul_k_neg D q y i)

/-- At `q = 0`, every raising generator `Eᵢ` and lowering generator `Fᵢ` vanishes. -/
@[simp] theorem e_zero (i : ι) : e D (0 : K) i = 0 := by
  have h := congrArg (fun x => k D (0 : K) (-D.coroot i) * x * k D (0 : K) (D.coroot i))
    (k_mul_e_mul_k_neg D (0 : K) (D.coroot i) i)
  simpa [D.pairing_root_coroot_self, mul_assoc, ← mul_assoc (k D (0 : K) (-D.coroot i))] using h
@[simp] theorem f_zero (i : ι) : f D (0 : K) i = 0 := by
  have h := congrArg (fun x => k D (0 : K) (D.coroot i) * x * k D (0 : K) (-D.coroot i))
    (k_mul_f_mul_k_neg D (0 : K) (-D.coroot i) i)
  simpa [D.pairing_root_coroot_self, mul_assoc, ← mul_assoc (k D (0 : K) (D.coroot i))] using h

theorem k_mul_e (y : Y) (i : ι) :
    k D q y * e D q i = q ^ D.pairing (D.root i) y • (e D q i * k D q y) := by
  simpa using congrArg (ofWithoutSerre D q) (WithoutSerre.k_mul_e D q y i)
theorem k_mul_f (y : Y) (i : ι) :
    k D q y * f D q i = q ^ (-D.pairing (D.root i) y) • (f D q i * k D q y) := by
  simpa using congrArg (ofWithoutSerre D q) (WithoutSerre.k_mul_f D q y i)
theorem e_mul_k (y : Y) (i : ι) :
    e D q i * k D q y = q ^ (-D.pairing (D.root i) y) • (k D q y * e D q i) := by
  simpa using congrArg (ofWithoutSerre D q) (WithoutSerre.e_mul_k D q y i)
theorem f_mul_k (y : Y) (i : ι) :
    f D q i * k D q y = q ^ D.pairing (D.root i) y • (k D q y * f D q i) := by
  simpa using congrArg (ofWithoutSerre D q) (WithoutSerre.f_mul_k D q y i)

theorem simpleK_mul_e (i j : ι) : simpleK D q i * e D q j =
    (q ^ D.symmetrizer i) ^ D.cartan i j • (e D q j * simpleK D q i) := by
  rw [simpleK_def, k_mul_e, zpow_pairing_simpleTorus]
theorem simpleKInv_mul_e (i j : ι) : simpleKInv D q i * e D q j =
    (q ^ D.symmetrizer i) ^ (-D.cartan i j) • (e D q j * simpleKInv D q i) := by
  rw [simpleKInv_def, k_mul_e, map_neg, zpow_neg_pairing_simpleTorus]
theorem e_mul_simpleK (i j : ι) : e D q j * simpleK D q i =
    (q ^ D.symmetrizer i) ^ (-D.cartan i j) • (simpleK D q i * e D q j) := by
  rw [simpleK_def, e_mul_k, zpow_neg_pairing_simpleTorus]
theorem e_mul_simpleKInv (i j : ι) : e D q j * simpleKInv D q i =
    (q ^ D.symmetrizer i) ^ D.cartan i j • (simpleKInv D q i * e D q j) := by
  rw [simpleKInv_def, e_mul_k, map_neg, neg_neg, zpow_pairing_simpleTorus]
theorem simpleK_mul_f (i j : ι) : simpleK D q i * f D q j =
    (q ^ D.symmetrizer i) ^ (-D.cartan i j) • (f D q j * simpleK D q i) := by
  rw [simpleK_def, k_mul_f, zpow_neg_pairing_simpleTorus]
theorem simpleKInv_mul_f (i j : ι) : simpleKInv D q i * f D q j =
    (q ^ D.symmetrizer i) ^ D.cartan i j • (f D q j * simpleKInv D q i) := by
  rw [simpleKInv_def, k_mul_f, map_neg, neg_neg, zpow_pairing_simpleTorus]
theorem f_mul_simpleK (i j : ι) : f D q j * simpleK D q i =
    (q ^ D.symmetrizer i) ^ D.cartan i j • (simpleK D q i * f D q j) := by
  rw [simpleK_def, f_mul_k, zpow_pairing_simpleTorus]
theorem f_mul_simpleKInv (i j : ι) : f D q j * simpleKInv D q i =
    (q ^ D.symmetrizer i) ^ (-D.cartan i j) • (simpleKInv D q i * f D q j) := by
  rw [simpleKInv_def, f_mul_k, map_neg, zpow_neg_pairing_simpleTorus]

variable {D q} in
/-- If `w` has weight `a` for `Kᵢ`, then `w` has weight `-a` for `Kᵢ⁻¹`. -/
theorem simpleKInv_mul_of_simpleK_mul {i : ι} {a : ℤ} {w : QuantizedEnvelopingAlgebra D q}
    (hK : simpleK D q i * w = (q ^ D.symmetrizer i) ^ a • (w * simpleK D q i)) :
    simpleKInv D q i * w = (q ^ D.symmetrizer i) ^ (-a) • (w * simpleKInv D q i) := by
  have h := congrArg (simpleKInv D q i * · * simpleKInv D q i) hK
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, simpleKInv_mul_simpleK_assoc,
    simpleK_mul_simpleKInv, mul_one] at h
  by_cases h0 : (q ^ D.symmetrizer i) ^ a = 0
  · have hw : w = 0 := by
      rw [← mul_one w, ← simpleKInv_mul_simpleK D q i, ← mul_assoc, h, h0, zero_smul, zero_mul]
    rw [hw, mul_zero, zero_mul, smul_zero]
  · rw [h, smul_smul, zpow_neg, inv_mul_cancel₀ h0, one_smul]

theorem k_mul_quantumDividedPower_e (q' : K) (y : Y) (i : ι) (n : ℕ) :
    k D q y * quantumDividedPower q' (e D q i) n =
      (q ^ D.pairing (D.root i) y) ^ n • (quantumDividedPower q' (e D q i) n * k D q y) :=
  mul_quantumDividedPower_of_mul_eq_smul_mul q' (k_mul_e D q y i) n
theorem k_mul_quantumDividedPower_f (q' : K) (y : Y) (i : ι) (n : ℕ) :
    k D q y * quantumDividedPower q' (f D q i) n =
      (q ^ (-D.pairing (D.root i) y)) ^ n • (quantumDividedPower q' (f D q i) n * k D q y) :=
  mul_quantumDividedPower_of_mul_eq_smul_mul q' (k_mul_f D q y i) n

theorem commute_simpleK_simpleK (i j : ι) : Commute (simpleK D q i) (simpleK D q j) :=
  commute_k_k D q (D.simpleTorus i) (D.simpleTorus j)
theorem commute_simpleK_simpleKInv (i j : ι) : Commute (simpleK D q i) (simpleKInv D q j) :=
  commute_k_k D q (D.simpleTorus i) (-D.simpleTorus j)
theorem commute_simpleKInv_simpleKInv (i j : ι) :
    Commute (simpleKInv D q i) (simpleKInv D q j) :=
  commute_k_k D q (-D.simpleTorus i) (-D.simpleTorus j)

/-! ### Commutator relations -/

/-- The diagonal commutator relation `Eᵢ Fᵢ - Fᵢ Eᵢ = (Kᵢ - Kᵢ⁻¹) / (qᵢ - qᵢ⁻¹)`. -/
theorem e_mul_f_sub_f_mul_e_self (i : ι) :
    e D q i * f D q i - f D q i * e D q i =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (simpleK D q i - simpleKInv D q i) := by
  simpa [simpleK_def, simpleKInv_def] using
    congrArg (ofWithoutSerre D q) (WithoutSerre.e_mul_f_sub_f_mul_e D q i i)

/-- The off-diagonal commutator relation `Eᵢ Fⱼ - Fⱼ Eᵢ = 0` for `i ≠ j`. -/
theorem e_mul_f_sub_f_mul_e_of_ne {i j : ι} (hij : i ≠ j) :
    e D q i * f D q j - f D q j * e D q i = 0 := by
  simpa [hij] using congrArg (ofWithoutSerre D q) (WithoutSerre.e_mul_f_sub_f_mul_e D q i j)

theorem commute_e_f {i j : ι} (hij : i ≠ j) : Commute (e D q i) (f D q j) :=
  sub_eq_zero.mp (e_mul_f_sub_f_mul_e_of_ne D q hij)

variable {D q} in
/-- For `i ≠ j` the divided powers of `Eᵢ` and `Fⱼ` commute, in any parameters. -/
theorem quantumDividedPower_e_mul_quantumDividedPower_f_of_ne {i j : ι} (hij : i ≠ j)
    (q' q'' : K) (a b : ℕ) :
    quantumDividedPower q' (e D q i) a * quantumDividedPower q'' (f D q j) b =
      quantumDividedPower q'' (f D q j) b * quantumDividedPower q' (e D q i) a :=
  (((commute_e_f D q hij).quantumDividedPower_left q' a).symm.quantumDividedPower_left q''
    b).symm.eq

/-- Combined `Eᵢ`--`Fⱼ` commutator formula. -/
theorem e_mul_f_sub_f_mul_e (i j : ι) :
    e D q i * f D q j - f D q j * e D q i =
      if i = j then
        (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
          (simpleK D q i - simpleKInv D q i)
      else 0 := by
  split_ifs with hij
  · exact hij ▸ e_mul_f_sub_f_mul_e_self D q i
  · exact e_mul_f_sub_f_mul_e_of_ne D q hij

section RankOne

variable {D q}

/-- Moving `K_y` left past a divided power of `Eᵢ`:
`Eᵢ^(n) K_y = (q^(-⟨αᵢ, y⟩))^n K_y Eᵢ^(n)`. -/
theorem quantumDividedPower_e_mul_k (q' : K) (y : Y) (i : ι) (n : ℕ) :
    quantumDividedPower q' (e D q i) n * k D q y =
      (q ^ (-D.pairing (D.root i) y)) ^ n • (k D q y * quantumDividedPower q' (e D q i) n) :=
  quantumDividedPower_mul_of_mul_eq_smul_mul q' (e_mul_k D q y i) n

/-- Moving `K_y` left past a divided power of `Fᵢ`:
`Fᵢ^(n) K_y = (q^⟨αᵢ, y⟩)^n K_y Fᵢ^(n)`. -/
theorem quantumDividedPower_f_mul_k (q' : K) (y : Y) (i : ι) (n : ℕ) :
    quantumDividedPower q' (f D q i) n * k D q y =
      (q ^ D.pairing (D.root i) y) ^ n • (k D q y * quantumDividedPower q' (f D q i) n) :=
  quantumDividedPower_mul_of_mul_eq_smul_mul q' (f_mul_k D q y i) n

/-- `Kᵢ Eᵢ^(n) = qᵢ^(2n) Eᵢ^(n) Kᵢ`. -/
theorem simpleK_mul_quantumDividedPower_e (q' : K) (i : ι) (n : ℕ) :
    simpleK D q i * quantumDividedPower q' (e D q i) n =
      ((q ^ D.symmetrizer i) ^ (2 : ℤ)) ^ n •
        (quantumDividedPower q' (e D q i) n * simpleK D q i) := by
  rw [simpleK_def, k_mul_quantumDividedPower_e, zpow_pairing_simpleTorus, D.cartan_apply_self]

/-- `Kᵢ⁻¹ Eᵢ^(n) = qᵢ^(-2n) Eᵢ^(n) Kᵢ⁻¹`. -/
theorem simpleKInv_mul_quantumDividedPower_e (q' : K) (i : ι) (n : ℕ) :
    simpleKInv D q i * quantumDividedPower q' (e D q i) n =
      ((q ^ D.symmetrizer i) ^ (-2 : ℤ)) ^ n •
        (quantumDividedPower q' (e D q i) n * simpleKInv D q i) := by
  rw [simpleKInv_def, k_mul_quantumDividedPower_e, map_neg, zpow_neg, zpow_pairing_simpleTorus,
    D.cartan_apply_self, ← zpow_neg]

/-- `Eᵢ^(n) Kᵢ = qᵢ^(-2n) Kᵢ Eᵢ^(n)`. -/
theorem quantumDividedPower_e_mul_simpleK (q' : K) (i : ι) (n : ℕ) :
    quantumDividedPower q' (e D q i) n * simpleK D q i =
      ((q ^ D.symmetrizer i) ^ (-2 : ℤ)) ^ n •
        (simpleK D q i * quantumDividedPower q' (e D q i) n) := by
  rw [simpleK_def, quantumDividedPower_e_mul_k, zpow_neg, zpow_pairing_simpleTorus,
    D.cartan_apply_self, ← zpow_neg]

/-- `Eᵢ^(n) Kᵢ⁻¹ = qᵢ^(2n) Kᵢ⁻¹ Eᵢ^(n)`. -/
theorem quantumDividedPower_e_mul_simpleKInv (q' : K) (i : ι) (n : ℕ) :
    quantumDividedPower q' (e D q i) n * simpleKInv D q i =
      ((q ^ D.symmetrizer i) ^ (2 : ℤ)) ^ n •
        (simpleKInv D q i * quantumDividedPower q' (e D q i) n) := by
  rw [simpleKInv_def, quantumDividedPower_e_mul_k, map_neg, neg_neg, zpow_pairing_simpleTorus,
    D.cartan_apply_self]

/-- The rank-one commutator
`Eᵢ^(m+1) Fᵢ - Fᵢ Eᵢ^(m+1) = Eᵢ^(m) (qᵢ^m Kᵢ - qᵢ^(-m) Kᵢ⁻¹) / (qᵢ - qᵢ⁻¹)`. -/
theorem quantumDividedPower_e_succ_mul_f_sub (i : ι) (m : ℕ)
    (hm : quantumFactorial (q ^ D.symmetrizer i) (m + 1) ≠ 0) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (m + 1) * f D q i -
        f D q i * quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (m + 1) =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) m *
          ((q ^ D.symmetrizer i) ^ (m : ℤ) • simpleK D q i -
            (q ^ D.symmetrizer i) ^ (-(m : ℤ)) • simpleKInv D q i)) := by
  set qi := q ^ D.symmetrizer i
  induction m with
  | zero =>
    have hq : qi - qi⁻¹ ≠ 0 := sub_inv_ne_zero_of_quantumFactorial_ne_zero one_ne_zero hm
    simp [quantumDividedPower_one hq, e_mul_f_sub_f_mul_e_self, simpleK_def, simpleKInv_def, qi]
  | succ m ih =>
    have h2 : quantumInteger qi ((m + 1 : ℕ) + 1) ≠ 0 := by
      exact quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hm
    have hE := mul_quantumDividedPower_self (e D q i) hm
    have hE' := mul_quantumDividedPower_self (q := qi) (e D q i)
      (quantumFactorial_ne_zero_of_le (Nat.le_succ _) hm)
    have hK := simpleK_mul_quantumDividedPower_e (D := D) (q := q) qi i (m + 1)
    have hK' := simpleKInv_mul_quantumDividedPower_e (D := D) (q := q) qi i (m + 1)
    have hq1 := sub_inv_ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero _) hm
    have hc1 := quantumInteger_succ_mul_zpow hq1 m
    have hc2 := quantumInteger_succ_mul_zpow_neg hq1 m
    have hcomm : ∀ x y z : QuantizedEnvelopingAlgebra D q,
        (x * y) * z - z * (x * y) = x * (y * z - z * y) + (x * z - z * x) * y := fun x y z => by
      simp only [mul_sub, sub_mul, mul_assoc]; abel
    refine smul_right_injective _ h2 ?_
    simp only
    rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← hE, hcomm, ih
      (quantumFactorial_ne_zero_of_le (Nat.le_succ _) hm), e_mul_f_sub_f_mul_e_self, mul_smul_comm,
      ← mul_assoc, hE']
    simp only [smul_mul_assoc, sub_mul, mul_sub, mul_smul_comm, hK, hK',
      show q ^ D.symmetrizer i = qi from rfl]
    linear_combination (norm := module)
      -hc1 • ((qi - qi⁻¹)⁻¹ • (quantumDividedPower qi (e D q i) (m + 1) * simpleK D q i)) +
      hc2 • ((qi - qi⁻¹)⁻¹ • (quantumDividedPower qi (e D q i) (m + 1) * simpleKInv D q i))

/-- `Kᵢ Fⱼⁿ = qᵢ^(-n aᵢⱼ) Fⱼⁿ Kᵢ`. -/
theorem simpleK_mul_f_pow (i j : ι) (n : ℕ) :
    simpleK D q i * f D q j ^ n =
      ((q ^ D.symmetrizer i) ^ (-D.cartan i j)) ^ n • (f D q j ^ n * simpleK D q i) :=
  mul_pow_of_mul_eq_smul_mul (simpleK_mul_f D q i j) n

/-- `Kᵢ⁻¹ Fⱼⁿ = qᵢ^(n aᵢⱼ) Fⱼⁿ Kᵢ⁻¹`. -/
theorem simpleKInv_mul_f_pow (i j : ι) (n : ℕ) :
    simpleKInv D q i * f D q j ^ n =
      ((q ^ D.symmetrizer i) ^ D.cartan i j) ^ n • (f D q j ^ n * simpleKInv D q i) :=
  mul_pow_of_mul_eq_smul_mul (simpleKInv_mul_f D q i j) n

/-- `K_y Fᵢⁿ = q^(-n⟨αᵢ, y⟩) Fᵢⁿ K_y`. -/
theorem k_mul_f_pow (y : Y) (i : ι) (n : ℕ) :
    k D q y * f D q i ^ n = (q ^ (-D.pairing (D.root i) y)) ^ n • (f D q i ^ n * k D q y) :=
  mul_pow_of_mul_eq_smul_mul (k_mul_f D q y i) n

/-- `Fᵢⁿ K_y = q^(n⟨αᵢ, y⟩) K_y Fᵢⁿ`. -/
theorem f_pow_mul_k (y : Y) (i : ι) (n : ℕ) :
    f D q i ^ n * k D q y = (q ^ D.pairing (D.root i) y) ^ n • (k D q y * f D q i ^ n) :=
  pow_mul_of_mul_eq_smul_mul (f_mul_k D q y i) n

/-- If a ring endomorphism of `U` maps `Fᵢ` to `Fᵢ K_y`, it maps every power `Fᵢⁿ` into the left
ideal `U Fᵢⁿ`. -/
theorem map_f_pow_mem_span_of_map_f
    {σ : QuantizedEnvelopingAlgebra D q →+* QuantizedEnvelopingAlgebra D q} {i : ι} {y : Y}
    (hσ : σ (f D q i) = f D q i * k D q y) (n : ℕ) :
    σ (f D q i ^ n) ∈ Submodule.span (QuantizedEnvelopingAlgebra D q) {f D q i ^ n} := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ih
    have h : f D q i ^ (n + 1) * k D q y ∈
        Submodule.span (QuantizedEnvelopingAlgebra D q) {f D q i ^ (n + 1)} := by
      rw [f_pow_mul_k, ← smul_mul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have h' : σ (f D q i ^ (n + 1)) = a • (f D q i ^ (n + 1) * k D q y) := by
      rw [pow_succ, map_mul, ← ha, hσ]
      simp only [smul_eq_mul, mul_assoc]
    exact h' ▸ Submodule.smul_mem _ a h

end RankOne

/-! ### The negative, toral and positive parts -/

@[simp] theorem ofWithoutSerre_positiveAlgHom (x : FreeAlgebra K ι) :
    ofWithoutSerre D q (WithoutSerre.positiveAlgHom D q x) = FreeAlgebra.lift K (e D q) x := by
  rw [WithoutSerre.positiveAlgHom_def, FreeAlgebra.hom_map_lift]
  exact congrArg (FreeAlgebra.lift K · x) (funext (ofWithoutSerre_e D q))
@[simp] theorem ofWithoutSerre_negativeAlgHom (x : FreeAlgebra K ι) :
    ofWithoutSerre D q (WithoutSerre.negativeAlgHom D q x) = FreeAlgebra.lift K (f D q) x := by
  rw [WithoutSerre.negativeAlgHom_def, FreeAlgebra.hom_map_lift]
  exact congrArg (FreeAlgebra.lift K · x) (funext (ofWithoutSerre_f D q))

variable {D q} in
/-- The radical of Lusztig's form vanishes on the `Eᵢ`. -/
theorem freeAlgebraLift_e_eq_zero_of_mem_halfRadical {x : FreeAlgebra K ι}
    (hx : x ∈ halfRadical (cartanBraiding D q)) :
    FreeAlgebra.lift K (e D q) x = 0 := by
  rw [← ofWithoutSerre_positiveAlgHom]
  exact PresentationRelation.quotientMap_positiveAlgHom_eq_zero hx

variable {D q} in
/-- The radical of Lusztig's form vanishes on the `Fᵢ`. -/
theorem freeAlgebraLift_f_eq_zero_of_mem_halfRadical {x : FreeAlgebra K ι}
    (hx : x ∈ halfRadical (cartanBraiding D q)) :
    FreeAlgebra.lift K (f D q) x = 0 := by
  rw [← ofWithoutSerre_negativeAlgHom]
  exact PresentationRelation.quotientMap_negativeAlgHom_eq_zero hx

/-- The algebra map `f → U`, `θᵢ ↦ Eᵢ`, from Lusztig's algebra `f = T / J`. -/
noncomputable def positiveHalf :
    Half (cartanBraiding D q) (cartanBraiding_symm D q) →ₐ[K] QuantizedEnvelopingAlgebra D q :=
  halfLift _ _ (FreeAlgebra.lift K (e D q)) fun _ => freeAlgebraLift_e_eq_zero_of_mem_halfRadical

/-- The algebra map `f → U`, `θᵢ ↦ Fᵢ`, from Lusztig's algebra `f = T / J`. -/
noncomputable def negativeHalf :
    Half (cartanBraiding D q) (cartanBraiding_symm D q) →ₐ[K] QuantizedEnvelopingAlgebra D q :=
  halfLift _ _ (FreeAlgebra.lift K (f D q)) fun _ => freeAlgebraLift_f_eq_zero_of_mem_halfRadical

@[simp] theorem positiveHalf_halfMk (x : FreeAlgebra K ι) :
    positiveHalf D q (halfMk _ (cartanBraiding_symm D q) x) = FreeAlgebra.lift K (e D q) x :=
  halfLift_halfMk _ _ _ _ x
@[simp] theorem negativeHalf_halfMk (x : FreeAlgebra K ι) :
    negativeHalf D q (halfMk _ (cartanBraiding_symm D q) x) = FreeAlgebra.lift K (f D q) x :=
  halfLift_halfMk _ _ _ _ x
@[simp] theorem positiveHalf_generator (i : ι) :
    positiveHalf D q (halfGenerator _ (cartanBraiding_symm D q) i) = e D q i := by
  rw [← halfMk_ι, positiveHalf_halfMk, FreeAlgebra.lift_ι_apply]
@[simp] theorem negativeHalf_generator (i : ι) :
    negativeHalf D q (halfGenerator _ (cartanBraiding_symm D q) i) = f D q i := by
  rw [← halfMk_ι, negativeHalf_halfMk, FreeAlgebra.lift_ι_apply]

/-- Conjugation `u ↦ K_y u K_(-y)` as an algebra automorphism. -/
noncomputable def conjK (y : Y) :
    QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q :=
  MulSemiringAction.toAlgEquiv K _ (ConjAct.toConjAct (kUnitsHom D q (.ofAdd y)))

@[simp] theorem conjK_apply (y : Y) (u : QuantizedEnvelopingAlgebra D q) :
    conjK D q y u = k D q y * u * k D q (-y) := by
  simp [conjK, ConjAct.units_smul_def]

/-- The inverse of conjugation by `K_y` is conjugation by `K_(-y)`. -/
@[simp] theorem conjK_symm (y : Y) : (conjK D q y).symm = conjK D q (-y) := by
  ext u
  simp [AlgEquiv.symm_apply_eq, mul_assoc]

/-- Conjugating the positive half by `K_y` rescales each generator `θᵢ` by `q^⟨αᵢ, y⟩`. -/
theorem k_mul_positiveHalf_mul_k_neg (y : Y)
    (v : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    k D q y * positiveHalf D q v * k D q (-y) =
      positiveHalf D q (halfScale _ (cartanBraiding_symm D q)
        (fun i => q ^ D.pairing (D.root i) y) v) := by
  have h : (conjK D q y).toAlgHom.comp (positiveHalf D q) =
      (positiveHalf D q).comp (halfScale _ (cartanBraiding_symm D q)
        (fun i => q ^ D.pairing (D.root i) y)) :=
    half_algHom_ext_generators _ _ fun i => by
      simp [k_mul_e_mul_k_neg]
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, conjK_apply] using DFunLike.congr_fun h v

/-- Moving `K_y` to the right of an element `v(E)` of the positive half rescales each generator `θᵢ`
in `v` by `q^⟨αᵢ, y⟩`. -/
theorem k_mul_positiveHalf (y : Y)
    (v : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    k D q y * positiveHalf D q v =
      positiveHalf D q (halfScale _ (cartanBraiding_symm D q)
        (fun i => q ^ D.pairing (D.root i) y) v) * k D q y := by
  rw [← k_mul_positiveHalf_mul_k_neg, mul_assoc _ (k D q (-y)), k_neg_mul_k, mul_one]

/-- Moving `K_y` to the left of an element `v(E)` of the positive half rescales each generator `θᵢ`
in `v` by `q^⟨αᵢ, -y⟩`. -/
theorem positiveHalf_mul_k (y : Y)
    (v : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    positiveHalf D q v * k D q y =
      k D q y * positiveHalf D q (halfScale _ (cartanBraiding_symm D q)
        (fun i => q ^ D.pairing (D.root i) (-y)) v) := by
  rw [← k_mul_positiveHalf_mul_k_neg, neg_neg, ← mul_assoc, ← mul_assoc, k_mul_k_neg, one_mul]

/-- Moving `Kᵢ` to the right of an element of the positive half applies the scaling `θⱼ ↦ χ i j θⱼ`
of the skew Leibniz rules. -/
theorem simpleK_mul_positiveHalf (i : ι)
    (v : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    simpleK D q i * positiveHalf D q v =
      positiveHalf D q (halfScale _ (cartanBraiding_symm D q) (cartanBraiding D q i) v) *
        simpleK D q i := by
  rw [simpleK_def, k_mul_positiveHalf, zpow_pairing_root_simpleTorus_eq_cartanBraiding]

/-- Moving `Kᵢ` to the left of an element of the positive half applies the scaling
`θⱼ ↦ (χ i j)⁻¹ θⱼ`. -/
theorem positiveHalf_mul_simpleK (i : ι)
    (v : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    positiveHalf D q v * simpleK D q i =
      simpleK D q i *
        positiveHalf D q (halfScale _ (cartanBraiding_symm D q) (cartanBraiding D q i)⁻¹ v) := by
  rw [simpleK_def, positiveHalf_mul_k, ← zpow_pairing_root_simpleTorus_eq_cartanBraiding]
  simp only [map_neg, zpow_neg]
  rfl

/-- Conjugating the positive half by `Kᵢ` applies the scaling `θⱼ ↦ χ i j θⱼ`. -/
theorem simpleK_mul_positiveHalf_mul_simpleKInv (i : ι)
    (v : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    simpleK D q i * positiveHalf D q v * simpleKInv D q i =
      positiveHalf D q (halfScale _ (cartanBraiding_symm D q) (cartanBraiding D q i) v) := by
  rw [simpleK_mul_positiveHalf, mul_assoc, simpleK_mul_simpleKInv, mul_one]

/-- Conjugating the positive half by `Kᵢ⁻¹` applies the scaling `θⱼ ↦ (χ i j)⁻¹ θⱼ`. -/
theorem simpleKInv_mul_positiveHalf_mul_simpleK (i : ι)
    (v : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    simpleKInv D q i * positiveHalf D q v * simpleK D q i =
      positiveHalf D q (halfScale _ (cartanBraiding_symm D q) (cartanBraiding D q i)⁻¹ v) := by
  rw [mul_assoc, positiveHalf_mul_simpleK, simpleKInv_mul_simpleK_assoc]

/-- The commutator of a raising generator with an element of the negative half, in terms of
the left and right skew derivatives of that element. -/
theorem e_mul_negativeHalf_sub_negativeHalf_mul_e (i : ι)
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    e D q i * negativeHalf D q x - negativeHalf D q x * e D q i =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (simpleK D q i * negativeHalf D q (halfRemove _ (cartanBraiding_symm D q) i x) -
          negativeHalf D q (halfRemoveRight _ (cartanBraiding_symm D q) i x) *
            simpleKInv D q i) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective _ _ x
  simpa only [map_sub, map_mul, map_smul, ofWithoutSerre_e, ofWithoutSerre_k,
    ofWithoutSerre_negativeAlgHom, halfRemove_halfMk, halfRemoveRight_halfMk, negativeHalf_halfMk,
    simpleK_def, simpleKInv_def] using
    congrArg (ofWithoutSerre D q)
      (WithoutSerre.e_mul_negativeAlgHom_sub_negativeAlgHom_mul_e D q i x)

/-- The rank-one commutator
`Eᵢ Fᵢⁿ⁺¹ - Fᵢⁿ⁺¹ Eᵢ = [n + 1]ᵢ Fᵢⁿ (qᵢ^(-n) Kᵢ - qᵢ^n Kᵢ⁻¹) / (qᵢ - qᵢ⁻¹)`. -/
theorem e_mul_f_pow_succ_sub (i : ι) (n : ℕ) :
    e D q i * f D q i ^ (n + 1) - f D q i ^ (n + 1) * e D q i =
      (quantumInteger (q ^ D.symmetrizer i) ((n : ℤ) + 1) *
          (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹) •
        (f D q i ^ n * ((q ^ D.symmetrizer i) ^ (-(n : ℤ)) • simpleK D q i -
          (q ^ D.symmetrizer i) ^ (n : ℤ) • simpleKInv D q i)) := by
  have h := e_mul_negativeHalf_sub_negativeHalf_mul_e D q i
    (halfMk _ (cartanBraiding_symm D q) (FreeAlgebra.ι K i ^ (n + 1)))
  simp only [halfRemove_halfMk, halfRemoveRight_halfMk, freeRemoveRight_eq_star, star_pow,
    FreeAlgebra.star_ι, freeRemove_ι_pow_succ, FreeAlgebra.star_smul] at h
  simp only [negativeHalf_halfMk, map_pow, map_smul, FreeAlgebra.lift_ι_apply,
    cartanBraiding_self] at h
  rw [h]
  by_cases hq1 : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ = 0
  · simp [hq1]
  have hs : ∑ m ∈ Finset.range (n + 1), ((q ^ D.symmetrizer i) ^ 2) ^ m =
      (q ^ D.symmetrizer i) ^ n * quantumInteger (q ^ D.symmetrizer i) ((n : ℤ) + 1) := by
    rw [← sum_range_pow_two_mul_eq_pow_mul_quantumInteger hq1]
    exact Finset.sum_congr rfl fun m _ => (pow_mul _ _ _).symm
  rw [hs]
  simp only [mul_smul_comm, smul_mul_assoc, simpleK_mul_f_pow, D.cartan_apply_self, mul_sub,
    smul_sub, smul_smul, zpow_neg, zpow_natCast]
  match_scalars
  · have ht := ne_zero_of_sub_inv_ne_zero hq1
    generalize q ^ D.symmetrizer i = t at ht ⊢
    have h2 : (t ^ (2 : ℤ))⁻¹ ^ n = (t ^ n)⁻¹ * (t ^ n)⁻¹ := by
      rw [zpow_two, inv_pow, ← mul_inv, ← mul_pow]
    rw [h2]
    field_simp
  · ring

/-- The commutator of an element of the positive half with a lowering generator, in terms of
the left and right skew derivatives of that element. -/
theorem positiveHalf_mul_f_sub_f_mul_positiveHalf (i : ι)
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    positiveHalf D q x * f D q i - f D q i * positiveHalf D q x =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (positiveHalf D q (halfRemoveRight _ (cartanBraiding_symm D q) i x) *
          simpleK D q i -
          simpleKInv D q i * positiveHalf D q (halfRemove _ (cartanBraiding_symm D q) i x)) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective _ _ x
  simpa only [map_sub, map_mul, map_smul, ofWithoutSerre_f, ofWithoutSerre_k,
    ofWithoutSerre_positiveAlgHom, halfRemove_halfMk, halfRemoveRight_halfMk, positiveHalf_halfMk,
    simpleK_def, simpleKInv_def] using
    congrArg (ofWithoutSerre D q)
      (WithoutSerre.positiveAlgHom_mul_f_sub_f_mul_positiveAlgHom D q i x)

/-- The algebra map `K[Y] → U` sending `e_y` to `K_y`. Its image is the subalgebra `U⁰` spanned by
the toral generators. -/
noncomputable def torusAlgHom : AddMonoidAlgebra K Y →ₐ[K] QuantizedEnvelopingAlgebra D q :=
  (ofWithoutSerre D q).comp (WithoutSerre.torusAlgHom D q)

@[simp] theorem torusAlgHom_single (y : Y) (c : K) :
    torusAlgHom D q (AddMonoidAlgebra.single y c) = c • k D q y := by
  simp [torusAlgHom]

/-- The torus map of `U` is the image of the torus map of the algebra without Serre relations. -/
@[simp] theorem ofWithoutSerre_torusAlgHom (a : AddMonoidAlgebra K Y) :
    ofWithoutSerre D q (WithoutSerre.torusAlgHom D q a) = torusAlgHom D q a := (rfl)

/-- The image of `f → U`, `θᵢ ↦ Fᵢ`, is the subalgebra `U⁻` generated by the `Fᵢ`. -/
theorem range_negativeHalf : (negativeHalf D q).range = Algebra.adjoin K (Set.range (f D q)) := by
  simpa only [← Set.range_comp, Function.comp_def, negativeHalf_generator] using
    (Algebra.adjoin_image_eq_range (negativeHalf D q)
      (adjoin_range_halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q))).symm

/-- Every element of `U⁻` is a linear combination of `F`-words `Fᵢ₁ ⋯ Fᵢₙ`. -/
theorem negativeHalf_mem_span_list_prod_f
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    negativeHalf D q x ∈ Submodule.span K (Set.range fun w : List ι => (w.map (f D q)).prod) := by
  rw [← Algebra.toSubmodule_adjoin_range, Subalgebra.mem_toSubmodule, ← range_negativeHalf]
  exact ⟨x, rfl⟩

/-- The image of `f → U`, `θᵢ ↦ Eᵢ`, is the subalgebra `U⁺` generated by the `Eᵢ`. -/
theorem range_positiveHalf : (positiveHalf D q).range = Algebra.adjoin K (Set.range (e D q)) := by
  simpa only [← Set.range_comp, Function.comp_def, positiveHalf_generator] using
    (Algebra.adjoin_image_eq_range (positiveHalf D q)
      (adjoin_range_halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q))).symm

/-- The image of `K[Y] → U` is the subalgebra `U⁰` generated by the toral generators `K_y`. -/
theorem range_torusAlgHom : (torusAlgHom D q).range = Algebra.adjoin K (Set.range (k D q)) := by
  simpa only [← Set.range_comp, Function.comp_def, AddMonoidAlgebra.basis_apply,
    torusAlgHom_single, one_smul] using
    (Algebra.adjoin_image_eq_range (torusAlgHom D q)
      (TauCeti.Algebra.adjoin_eq_top_of_span_eq_top (AddMonoidAlgebra.basis Y K).span_eq)).symm

/-- When `aᵢⱼ = 0`, `Eᵢ` and `Eⱼ` commute. -/
theorem commute_e_e_of_cartan_eq_zero {i j : ι} (hcartan : D.cartan i j = 0) :
    Commute (e D q i) (e D q j) := by
  simpa [sub_eq_zero, commute_iff_eq] using
    freeAlgebraLift_e_eq_zero_of_mem_halfRadical (D := D) (q := q)
      (ι_mul_ι_sub_mem_halfRadical (i := i) (j := j) (by simp [cartanBraiding_apply, hcartan])
      (by rw [cartanBraiding_symm D q j i]; simp [cartanBraiding_apply, hcartan]))

/-- When `aᵢⱼ = 0`, `Fᵢ` and `Fⱼ` commute. -/
theorem commute_f_f_of_cartan_eq_zero {i j : ι} (hcartan : D.cartan i j = 0) :
    Commute (f D q i) (f D q j) := by
  simpa [sub_eq_zero, commute_iff_eq] using
    freeAlgebraLift_f_eq_zero_of_mem_halfRadical (D := D) (q := q)
      (ι_mul_ι_sub_mem_halfRadical (i := i) (j := j) (by simp [cartanBraiding_apply, hcartan])
      (by rw [cartanBraiding_symm D q j i]; simp [cartanBraiding_apply, hcartan]))

/-! ### Universal property and generator induction -/

/-- A tuple of elements `(e, f, k)` in a `K`-algebra `A` satisfying the defining relations of
`QuantizedEnvelopingAlgebra D q`. Extensional on `(e, f, k)`. -/
@[ext]
structure GeneratorTuple (A : Type*) [Ring A] [Algebra K A]
    extends WithoutSerre.GeneratorTuple D q A where
  /-- The radical of Lusztig's form vanishes on the `e i`. -/
  radical_e : ∀ x ∈ halfRadical (cartanBraiding D q), FreeAlgebra.lift K e x = 0
  /-- The radical of Lusztig's form vanishes on the `f i`. -/
  radical_f : ∀ x ∈ halfRadical (cartanBraiding D q), FreeAlgebra.lift K f x = 0

section Lift

variable {D q} {A : Type*} [Ring A] [Algebra K A]

/-- **Universal property of `QuantizedEnvelopingAlgebra`**: a `GeneratorTuple` in a `K`-algebra `A`
extends uniquely to a `K`-algebra homomorphism `QuantizedEnvelopingAlgebra D q →ₐ[K] A`. -/
noncomputable def lift (T : GeneratorTuple D q A) : QuantizedEnvelopingAlgebra D q →ₐ[K] A :=
  PresentationRelation.lift (WithoutSerre.lift T.toGeneratorTuple)
    (fun x hx => by
      rw [WithoutSerre.positiveAlgHom_def, FreeAlgebra.hom_map_lift]
      simpa only [Function.comp_def, WithoutSerre.lift_e] using T.radical_e x hx)
    (fun x hx => by
      rw [WithoutSerre.negativeAlgHom_def, FreeAlgebra.hom_map_lift]
      simpa only [Function.comp_def, WithoutSerre.lift_f] using T.radical_f x hx)

/-- `lift T` restricts along the quotient map to the lift of the underlying tuple of `U'`. -/
@[simp] theorem lift_comp_ofWithoutSerre (T : GeneratorTuple D q A) :
    (lift T).comp (ofWithoutSerre D q) = WithoutSerre.lift T.toGeneratorTuple :=
  AlgHom.ext fun u => PresentationRelation.lift_quotientMap _ _ _ u

@[simp] theorem lift_generator (T : GeneratorTuple D q A) (g : Generator ι Y) :
    lift T (generator D q g) = T.toFun g := by
  rw [← mkAlgHom_ι, ← ofWithoutSerre_comp_mkAlgHom, AlgHom.comp_apply]
  simpa only [AlgHom.comp_apply, WithoutSerre.lift_mkAlgHom, FreeAlgebra.lift_ι_apply] using
    DFunLike.congr_fun (lift_comp_ofWithoutSerre T)
      (WithoutSerre.mkAlgHom D q (FreeAlgebra.ι K g))

@[simp] theorem lift_e (T : GeneratorTuple D q A) (i : ι) : lift T (e D q i) = T.e i :=
  (lift_generator T (.e i)).trans (WithoutSerre.GeneratorTuple.toFun_e _ i)
@[simp] theorem lift_f (T : GeneratorTuple D q A) (i : ι) : lift T (f D q i) = T.f i :=
  (lift_generator T (.f i)).trans (WithoutSerre.GeneratorTuple.toFun_f _ i)
@[simp] theorem lift_k (T : GeneratorTuple D q A) (y : Y) : lift T (k D q y) = T.k y :=
  (lift_generator T (.k y)).trans (WithoutSerre.GeneratorTuple.toFun_k _ y)
@[simp] theorem lift_simpleK (T : GeneratorTuple D q A) (i : ι) :
    lift T (simpleK D q i) = T.k (D.simpleTorus i) := lift_k T (D.simpleTorus i)
@[simp] theorem lift_simpleKInv (T : GeneratorTuple D q A) (i : ι) :
    lift T (simpleKInv D q i) = T.k (-D.simpleTorus i) := lift_k T (-D.simpleTorus i)

/-- Two `K`-algebra homomorphisms out of `QuantizedEnvelopingAlgebra D q` agreeing on `e`, `f`, and
`k` are equal. -/
@[ext high]
theorem hom_ext {B : Type*} [Semiring B] [Algebra K B]
    {φ ψ : QuantizedEnvelopingAlgebra D q →ₐ[K] B}
    (he : ∀ i, φ (e D q i) = ψ (e D q i)) (hf : ∀ i, φ (f D q i) = ψ (f D q i))
    (hk : ∀ y, φ (k D q y) = ψ (k D q y)) : φ = ψ :=
  PresentationRelation.hom_ext
    (fun i => (ofWithoutSerre_e D q i).symm ▸ he i)
    (fun i => (ofWithoutSerre_f D q i).symm ▸ hf i)
    (fun y => (ofWithoutSerre_k D q y).symm ▸ hk y)

/-- Equivalence between `K`-algebra maps `QuantizedEnvelopingAlgebra D q →ₐ[K] A` and
`GeneratorTuple D q A`. -/
noncomputable def liftEquiv :
    (QuantizedEnvelopingAlgebra D q →ₐ[K] A) ≃ GeneratorTuple D q A where
  toFun φ :=
    { e := fun i => φ (e D q i), f := fun i => φ (f D q i), k := fun y => φ (k D q y)
      k_zero := by rw [← map_one φ, ← k_zero D q]
      k_mul_k := fun y z => by rw [← map_mul, k_mul_k]
      conjugate_e := fun y i => by simpa using congrArg φ (k_mul_e_mul_k_neg D q y i)
      conjugate_f := fun y i => by simpa using congrArg φ (k_mul_f_mul_k_neg D q y i)
      commutator_self := fun i => by
        simpa [simpleK_def, simpleKInv_def] using congrArg φ (e_mul_f_sub_f_mul_e_self D q i)
      commutator_ne := fun hij => by simpa using congrArg φ (e_mul_f_sub_f_mul_e_of_ne D q hij)
      radical_e := fun x hx => by
        simpa [FreeAlgebra.hom_map_lift, Function.comp_def] using
          congrArg φ (freeAlgebraLift_e_eq_zero_of_mem_halfRadical hx)
      radical_f := fun x hx => by
        simpa [FreeAlgebra.hom_map_lift, Function.comp_def] using
          congrArg φ (freeAlgebraLift_f_eq_zero_of_mem_halfRadical hx) }
  invFun := lift
  left_inv φ := hom_ext (fun _ => lift_e _ _) (fun _ => lift_f _ _) (fun _ => lift_k _ _)
  right_inv T := by ext <;> simp

@[simp] theorem liftEquiv_apply_e (φ : QuantizedEnvelopingAlgebra D q →ₐ[K] A) (i : ι) :
    (liftEquiv φ).e i = φ (e D q i) := (rfl)
@[simp] theorem liftEquiv_apply_f (φ : QuantizedEnvelopingAlgebra D q →ₐ[K] A) (i : ι) :
    (liftEquiv φ).f i = φ (f D q i) := (rfl)
@[simp] theorem liftEquiv_apply_k (φ : QuantizedEnvelopingAlgebra D q →ₐ[K] A) (y : Y) :
    (liftEquiv φ).k y = φ (k D q y) := (rfl)
@[simp] theorem liftEquiv_symm_apply (T : GeneratorTuple D q A) : liftEquiv.symm T = lift T := (rfl)

end Lift

/-- The generators `Generator ι Y` generate `QuantizedEnvelopingAlgebra D q` as a `K`-algebra. -/
theorem adjoin_range_generator :
    Algebra.adjoin K (Set.range (generator D q)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  have h : FreeAlgebra.lift K (generator D q) = mkAlgHom D q :=
    FreeAlgebra.hom_ext (funext fun g => by simp)
  rw [h, AlgHom.range_eq_top]
  exact mkAlgHom_surjective D q

variable (K) in
/-- At `q = 0`, where all `Eᵢ` and `Fᵢ` vanish, the group algebra of `Y` maps onto `U_q(D)`. -/
theorem torusAlgHom_zero_surjective : Function.Surjective (torusAlgHom D (0 : K)) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_generator, Algebra.adjoin_le_iff]
  rintro _ ⟨i | i | y, rfl⟩
  · exact ⟨0, by rw [map_zero, ← e_def, e_zero]⟩
  · exact ⟨0, by rw [map_zero, ← f_def, f_zero]⟩
  · exact ⟨.single y 1, (torusAlgHom_single D 0 y 1).trans (by rw [one_smul, k_def])⟩

/-- Induction principle on `QuantizedEnvelopingAlgebra D q`: a predicate holding on scalars and on
all generators `e i`, `f i`, `k y`, and closed under addition and multiplication, holds everywhere.
-/
@[elab_as_elim]
theorem induction {P : QuantizedEnvelopingAlgebra D q → Prop}
    (algebraMap' : ∀ c : K, P (algebraMap K (QuantizedEnvelopingAlgebra D q) c))
    (e : ∀ i : ι, P (QuantizedEnvelopingAlgebra.e D q i))
    (f : ∀ i : ι, P (QuantizedEnvelopingAlgebra.f D q i))
    (k : ∀ y : Y, P (QuantizedEnvelopingAlgebra.k D q y))
    (add : ∀ a b, P a → P b → P (a + b)) (mul : ∀ a b, P a → P b → P (a * b))
    (u : QuantizedEnvelopingAlgebra D q) : P u := by
  have hu : u ∈ Algebra.adjoin K (Set.range (generator D q)) := by
    rw [adjoin_range_generator]; exact Algebra.mem_top
  induction hu using Algebra.adjoin_induction with
  | mem _ hx => rcases hx with ⟨i | i | y, rfl⟩; exacts [e i, f i, k y]
  | algebraMap c => exact algebraMap' c
  | add a b _ _ ha hb => exact add a b ha hb
  | mul a b _ _ ha hb => exact mul a b ha hb

/-- An element commuting with all generators `e i`, `f i`, and `k y` commutes with every element of
`QuantizedEnvelopingAlgebra D q`. -/
theorem commute_of_commute_generators {z : QuantizedEnvelopingAlgebra D q}
    (he : ∀ i, Commute (e D q i) z) (hf : ∀ i, Commute (f D q i) z)
    (hk : ∀ y, Commute (k D q y) z) (u : QuantizedEnvelopingAlgebra D q) : Commute u z := by
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (R := K)
    (s := Set.range (generator D q)) ?_ ?_).symm
  · rw [adjoin_range_generator]; exact Algebra.mem_top
  · rintro _ ⟨i | i | y, rfl⟩; exacts [(he i).symm, (hf i).symm, (hk y).symm]

section Stable

variable {D q} {M : Type*} [AddCommMonoid M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- A `K`-subspace of a `QuantizedEnvelopingAlgebra D q`-module that is stable under all `e i`,
`f i` and `k y` is stable under every element of `QuantizedEnvelopingAlgebra D q`. -/
theorem _root_.Submodule.smul_mem_of_quantizedEnvelopingAlgebra_generators (W : Submodule K M)
    (he : ∀ i, ∀ x ∈ W, e D q i • x ∈ W) (hf : ∀ i, ∀ x ∈ W, f D q i • x ∈ W)
    (hk : ∀ y, ∀ x ∈ W, k D q y • x ∈ W) (u : QuantizedEnvelopingAlgebra D q) {x : M}
    (hx : x ∈ W) : u • x ∈ W := by
  refine W.smul_mem_of_mem_adjoin (s := Set.range (generator D q)) ?_
    (adjoin_range_generator D q ▸ Algebra.mem_top) hx
  rintro _ ⟨i | i | y, rfl⟩
  · rw [generator_e]; exact he i
  · rw [generator_f]; exact hf i
  · rw [generator_k]; exact hk y

/-- The `K`-span of a set `s` in a `QuantizedEnvelopingAlgebra D q`-module is stable under every
element of `QuantizedEnvelopingAlgebra D q` if all `e i`, `f i` and `k y` map `s` into it. -/
theorem smul_mem_span_of_generators {s : Set M}
    (he : ∀ i, ∀ x ∈ s, e D q i • x ∈ Submodule.span K s)
    (hf : ∀ i, ∀ x ∈ s, f D q i • x ∈ Submodule.span K s)
    (hk : ∀ y, ∀ x ∈ s, k D q y • x ∈ Submodule.span K s) (u : QuantizedEnvelopingAlgebra D q)
    {x : M} (hx : x ∈ Submodule.span K s) : u • x ∈ Submodule.span K s :=
  (Submodule.span K s).smul_mem_of_quantizedEnvelopingAlgebra_generators
    (fun i _ => smul_mem_span_of_forall_smul_mem (he i))
    (fun i _ => smul_mem_span_of_forall_smul_mem (hf i))
    (fun y _ => smul_mem_span_of_forall_smul_mem (hk y)) u hx

end Stable

/-- For a root-annihilating coweight `c ∈ Y` (`⟨αᵢ, c⟩ = 0` for all `i`), `K_c` commutes with every
element of `QuantizedEnvelopingAlgebra D q`. -/
theorem commute_k_of_pairing_root_eq_zero {c : Y}
    (hc : ∀ i, D.pairing (D.root i) c = 0) (u : QuantizedEnvelopingAlgebra D q) :
    Commute u (k D q c) := by
  refine commute_of_commute_generators D q (fun i => ?_) (fun i => ?_)
    (fun y => commute_k_k D q y c) u
  · rw [Commute, SemiconjBy, e_mul_k, hc i, neg_zero, zpow_zero, one_smul]
  · rw [Commute, SemiconjBy, f_mul_k, hc i, zpow_zero, one_smul]

/-- For a root-annihilating coweight `c ∈ Y` (`⟨αᵢ, c⟩ = 0` for all `i`), `K_c` belongs to the
center of `QuantizedEnvelopingAlgebra D q`. -/
theorem k_mem_center_of_pairing_root_eq_zero {c : Y} (hc : ∀ i, D.pairing (D.root i) c = 0) :
    k D q c ∈ Subalgebra.center K (QuantizedEnvelopingAlgebra D q) :=
  Subalgebra.mem_center_iff.mpr (commute_k_of_pairing_root_eq_zero D q hc)

/-! ### Diagonal rescaling, Chevalley involution, word reversal, and datum functoriality -/

private noncomputable def rescaleTuple (c : ι → Kˣ) :
    GeneratorTuple D q (QuantizedEnvelopingAlgebra D q) where
  e i := (c i : K) • e D q i
  f i := (c i : K)⁻¹ • f D q i
  k y := k D q y
  k_zero := k_zero D q
  k_mul_k := k_mul_k D q
  conjugate_e y i := by rw [mul_smul_comm, smul_mul_assoc, k_mul_e_mul_k_neg, smul_comm]
  conjugate_f y i := by rw [mul_smul_comm, smul_mul_assoc, k_mul_f_mul_k_neg, smul_comm]
  commutator_self i := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_inv_cancel₀ (c i).ne_zero,
      inv_mul_cancel₀ (c i).ne_zero, one_smul, one_smul, e_mul_f_sub_f_mul_e_self,
      simpleK_def, simpleKInv_def]
  commutator_ne {i j} hij := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((c j : K)⁻¹) (c i : K), ← smul_sub,
      e_mul_f_sub_f_mul_e_of_ne D q hij, smul_zero]
  radical_e x hx := by
    rw [← FreeAlgebra.lift_diagScale]
    exact freeAlgebraLift_e_eq_zero_of_mem_halfRadical (diagScale_mem_halfRadical _ hx)
  radical_f x hx := by
    rw [← FreeAlgebra.lift_diagScale]
    exact freeAlgebraLift_f_eq_zero_of_mem_halfRadical (diagScale_mem_halfRadical _ hx)

/-- Diagonal rescaling automorphism of `QuantizedEnvelopingAlgebra D q`: for units `c : ι → Kˣ`,
sends `Eᵢ ↦ cᵢ • Eᵢ`, `Fᵢ ↦ cᵢ⁻¹ • Fᵢ`, and `K_y ↦ K_y`. -/
noncomputable def rescale (c : ι → Kˣ) :
    QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q :=
  AlgEquiv.ofAlgHom (lift (rescaleTuple D q c)) (lift (rescaleTuple D q fun i => (c i)⁻¹))
    (by ext i <;> simp [rescaleTuple, smul_smul, Units.ne_zero])
    (by ext i <;> simp [rescaleTuple, smul_smul, Units.ne_zero])

@[simp] theorem rescale_e (c : ι → Kˣ) (i : ι) :
    rescale D q c (e D q i) = (c i : K) • e D q i := lift_e (rescaleTuple D q c) i
@[simp] theorem rescale_f (c : ι → Kˣ) (i : ι) :
    rescale D q c (f D q i) = (c i : K)⁻¹ • f D q i := lift_f (rescaleTuple D q c) i
@[simp] theorem rescale_k (c : ι → Kˣ) (y : Y) :
    rescale D q c (k D q y) = k D q y := lift_k (rescaleTuple D q c) y
@[simp] theorem rescale_symm (c : ι → Kˣ) :
    (rescale D q c).symm = rescale D q (fun i => (c i)⁻¹) := by ext; rfl

/-- The composite of the diagonal rescalings by `c` and `d` is the diagonal rescaling by `c * d`. -/
theorem rescale_mul_rescale (c d : ι → Kˣ) :
    rescale D q c * rescale D q d = rescale D q (c * d) := by
  refine AlgEquiv.coe_toAlgHom_injective (hom_ext (fun i => ?_) (fun i => ?_) fun y => ?_)
  · simp [AlgEquiv.mul_apply, smul_smul, mul_comm]
  · simp [AlgEquiv.mul_apply, smul_smul]
  · simp [AlgEquiv.mul_apply]

/-- The diagonal rescalings `rescale D q c`, as a homomorphism from the group of families of units
to the group of automorphisms of `QuantizedEnvelopingAlgebra D q`. -/
noncomputable def rescaleHom : (ι → Kˣ) →*
    (QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q) :=
  MonoidHom.mk' (rescale D q) fun c d => (rescale_mul_rescale D q c d).symm

@[simp] theorem rescaleHom_apply (c : ι → Kˣ) : rescaleHom D q c = rescale D q c := (rfl)

/-- The diagonal rescaling by the family of units `1` is the identity. -/
@[simp] theorem rescale_one : rescale D q (1 : ι → Kˣ) = 1 := by
  rw [← rescaleHom_apply, map_one]

/-- For `q ≠ 0`, conjugation by `K_y` is the diagonal rescaling `Eᵢ ↦ q^⟨αᵢ, y⟩ Eᵢ`,
`Fᵢ ↦ q^(-⟨αᵢ, y⟩) Fᵢ`. -/
theorem conjK_eq_rescale (hq : q ≠ 0) (y : Y) :
    conjK D q y = rescale D q (fun i => Units.mk0 q hq ^ D.pairing (D.root i) y) := by
  refine AlgEquiv.coe_toAlgHom_injective (hom_ext (fun i => ?_) (fun i => ?_) fun z => ?_)
  · simp [k_mul_e_mul_k_neg]
  · simp [k_mul_f_mul_k_neg]
  · simp

/-- For `q ≠ 0`, conjugation by `Kᵢ` is the diagonal rescaling `Eⱼ ↦ qᵢ^(aᵢⱼ) Eⱼ`,
`Fⱼ ↦ qᵢ^(-aᵢⱼ) Fⱼ`. -/
theorem conjK_simpleTorus (hq : q ≠ 0) (i : ι) :
    conjK D q (D.simpleTorus i) =
      rescale D q (fun j => (Units.mk0 q hq ^ D.symmetrizer i) ^ D.cartan i j) := by
  rw [conjK_eq_rescale D q hq]
  congr 1
  ext j
  simp [zpow_pairing_simpleTorus]

/-- For `q ≠ 0`, conjugation by `Kᵢ` followed by the signs `Eⱼ ↦ (-1)^(aᵢⱼ) Eⱼ`,
`Fⱼ ↦ (-1)^(aᵢⱼ) Fⱼ` is the diagonal rescaling `Eⱼ ↦ (-qᵢ)^(aᵢⱼ) Eⱼ`, `Fⱼ ↦ (-qᵢ)^(-aᵢⱼ) Fⱼ`. -/
theorem rescale_mul_conjK_simpleTorus (hq : q ≠ 0) (i : ι) :
    rescale D q (fun j => (-1) ^ D.cartan i j) * conjK D q (D.simpleTorus i) =
      rescale D q (fun j => (-Units.mk0 q hq ^ D.symmetrizer i) ^ D.cartan i j) := by
  rw [conjK_simpleTorus D q hq, rescale_mul_rescale]
  congr 1
  ext j
  rw [Pi.mul_apply, ← mul_zpow, neg_one_mul]

private noncomputable def chevalleyTuple :
    GeneratorTuple D q (QuantizedEnvelopingAlgebra D q) where
  e := f D q
  f := e D q
  k y := k D q (-y)
  k_zero := by simp
  k_mul_k y z := by rw [k_mul_k, neg_add_rev, add_comm]
  conjugate_e y i := by simpa only [map_neg, neg_neg] using k_mul_f_mul_k_neg D q (-y) i
  conjugate_f y i := by simpa only [map_neg] using k_mul_e_mul_k_neg D q (-y) i
  commutator_self i := by
    simpa only [neg_sub, ← smul_neg, simpleK_def, simpleKInv_def, neg_neg] using
      congrArg Neg.neg (e_mul_f_sub_f_mul_e_self D q i)
  commutator_ne hij := by
    simpa only [neg_sub, neg_zero] using congrArg Neg.neg (e_mul_f_sub_f_mul_e_of_ne D q hij.symm)
  radical_e _ := freeAlgebraLift_f_eq_zero_of_mem_halfRadical
  radical_f _ := freeAlgebraLift_e_eq_zero_of_mem_halfRadical

/-- The Chevalley `K`-algebra involution `ω` of `QuantizedEnvelopingAlgebra D q`, swapping
`Eᵢ ↔ Fᵢ` and sending `K_y ↦ K_(-y)`. -/
noncomputable def chevalleyInvolution :
    QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q :=
  AlgEquiv.ofAlgHom (lift (chevalleyTuple D q)) (lift (chevalleyTuple D q))
    (by ext <;> simp [chevalleyTuple]) (by ext <;> simp [chevalleyTuple])

@[simp] theorem chevalleyInvolution_e (i : ι) :
    chevalleyInvolution D q (e D q i) = f D q i := lift_e (chevalleyTuple D q) i
@[simp] theorem chevalleyInvolution_f (i : ι) :
    chevalleyInvolution D q (f D q i) = e D q i := lift_f (chevalleyTuple D q) i
@[simp] theorem chevalleyInvolution_k (y : Y) :
    chevalleyInvolution D q (k D q y) = k D q (-y) := lift_k (chevalleyTuple D q) y
@[simp] theorem chevalleyInvolution_symm :
    (chevalleyInvolution D q).symm = chevalleyInvolution D q := by ext; rfl
@[simp] theorem chevalleyInvolution_chevalleyInvolution (u : QuantizedEnvelopingAlgebra D q) :
    chevalleyInvolution D q (chevalleyInvolution D q u) = u :=
  (chevalleyInvolution D q).symm_apply_apply u

/-- The Chevalley involution exchanges the two canonical maps from `f`. -/
@[simp] theorem chevalleyInvolution_negativeHalf
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    chevalleyInvolution D q (negativeHalf D q x) = positiveHalf D q x := by
  have h : (chevalleyInvolution D q : _ →ₐ[K] _).comp (negativeHalf D q) = positiveHalf D q :=
    half_algHom_ext_generators (cartanBraiding D q) (cartanBraiding_symm D q) fun i => by simp
  exact DFunLike.congr_fun h x

/-- The Chevalley involution exchanges the two canonical maps from `f`. -/
@[simp] theorem chevalleyInvolution_positiveHalf
    (z : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    chevalleyInvolution D q (positiveHalf D q z) = negativeHalf D q z := by
  rw [← chevalleyInvolution_negativeHalf, chevalleyInvolution_chevalleyInvolution]

/-- Moving `K_y` from left to right past an element of the negative half rescales each generator
`θᵢ` by `q^(-⟨αᵢ, y⟩)`. -/
theorem k_mul_negativeHalf (y : Y) (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    k D q y * negativeHalf D q x =
      negativeHalf D q (halfScale _ (cartanBraiding_symm D q) (torusScale D q y) x) *
        k D q y := by
  have h := congrArg (chevalleyInvolution D q) (k_mul_positiveHalf_mul_k_neg D q (-y) x)
  simp only [map_mul, chevalleyInvolution_k, chevalleyInvolution_positiveHalf, neg_neg] at h
  rw [show torusScale D q y = fun i => q ^ D.pairing (D.root i) (-y) from
    funext fun i => by rw [torusScale_apply, map_neg], ← h, mul_assoc _ (k D q (-y)), k_neg_mul_k,
    mul_one]

/-- Moving `K_y` from right to left past an element of the negative half rescales each generator
`θᵢ` by `q^⟨αᵢ, y⟩`. -/
theorem negativeHalf_mul_k (y : Y) (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    negativeHalf D q x * k D q y =
      k D q y * negativeHalf D q
        (halfScale _ (cartanBraiding_symm D q) (torusScale D q (-y)) x) := by
  rw [← one_mul (negativeHalf D q x * k D q y), ← k_mul_k_neg D q y, mul_assoc,
    ← mul_assoc (k D q (-y)), k_mul_negativeHalf, mul_assoc (negativeHalf D q _), k_neg_mul_k,
    mul_one]

/-- The Chevalley involution carries `u` into `U⁻` if and only if `u ∈ U⁺`. -/
theorem chevalleyInvolution_mem_range_negativeHalf_iff
    {u : QuantizedEnvelopingAlgebra D q} :
    chevalleyInvolution D q u ∈ (negativeHalf D q).range ↔ u ∈ (positiveHalf D q).range := by
  simp only [AlgHom.mem_range]
  refine exists_congr fun x => ?_
  rw [← chevalleyInvolution_positiveHalf, (chevalleyInvolution D q).injective.eq_iff]

/-- The Chevalley involution carries `u` into `U⁺` if and only if `u ∈ U⁻`. -/
theorem chevalleyInvolution_mem_range_positiveHalf_iff
    {u : QuantizedEnvelopingAlgebra D q} :
    chevalleyInvolution D q u ∈ (positiveHalf D q).range ↔ u ∈ (negativeHalf D q).range := by
  simp only [AlgHom.mem_range]
  refine exists_congr fun x => ?_
  rw [← chevalleyInvolution_negativeHalf, (chevalleyInvolution D q).injective.eq_iff]

noncomputable section Reversal

open MulOpposite

local notation "U" => QuantizedEnvelopingAlgebra D q

private def reverseTuple : GeneratorTuple D q Uᵐᵒᵖ where
  e i := op (e D q i)
  f i := op (f D q i)
  k y := op (k D q (-y))
  k_zero := by simp
  k_mul_k y z := unop_injective <| by simp [neg_add_rev]
  conjugate_e y i := unop_injective <| by
    simpa [mul_assoc] using k_mul_e_mul_k_neg D q y i
  conjugate_f y i := unop_injective <| by
    simpa [mul_assoc] using k_mul_f_mul_k_neg D q y i
  commutator_self i := unop_injective <| by
    simpa [neg_sub, ← smul_neg, simpleK_def, simpleKInv_def] using
      congrArg Neg.neg (e_mul_f_sub_f_mul_e_self D q i)
  commutator_ne hij := unop_injective <| by
    simpa [neg_sub] using congrArg Neg.neg (e_mul_f_sub_f_mul_e_of_ne D q hij)
  radical_e _ := lift_op_eq_zero_of_mem_halfRadical (cartanBraiding_symm D q)
    fun _ => freeAlgebraLift_e_eq_zero_of_mem_halfRadical
  radical_f _ := lift_op_eq_zero_of_mem_halfRadical (cartanBraiding_symm D q)
    fun _ => freeAlgebraLift_f_eq_zero_of_mem_halfRadical

private theorem reverse_comp_self :
    (AlgHom.opComm (lift (reverseTuple D q))).comp (lift (reverseTuple D q)) =
      AlgHom.id K U := by
  apply hom_ext <;> intro <;> simp [AlgHom.opComm_apply_apply, reverseTuple]

/-- The anti-involution fixing the original root generators and sending `K_y` to `K_(-y)`. -/
def reverseOpEquiv : U ≃ₐ[K] Uᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (lift (reverseTuple D q)) (AlgHom.opComm (lift (reverseTuple D q)))
    (AlgHom.ext fun a => unop_injective <| by
      simpa [AlgHom.opComm_apply_apply] using AlgHom.congr_fun (reverse_comp_self D q) (unop a))
    (reverse_comp_self D q)

@[simp] theorem reverseOpEquiv_e (i : ι) : reverseOpEquiv D q (e D q i) = op (e D q i) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_apply, reverseTuple]

@[simp] theorem reverseOpEquiv_f (i : ι) : reverseOpEquiv D q (f D q i) = op (f D q i) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_apply, reverseTuple]

@[simp] theorem reverseOpEquiv_k (y : Y) : reverseOpEquiv D q (k D q y) = op (k D q (-y)) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_apply, reverseTuple]

@[simp] theorem reverseOpEquiv_simpleK (i : ι) :
    reverseOpEquiv D q (simpleK D q i) = op (simpleKInv D q i) := by
  simp [simpleK_def, simpleKInv_def]

@[simp] theorem reverseOpEquiv_simpleKInv (i : ι) :
    reverseOpEquiv D q (simpleKInv D q i) = op (simpleK D q i) := by
  simp [simpleK_def, simpleKInv_def]

@[simp] theorem reverseOpEquiv_symm_apply (x : Uᵐᵒᵖ) :
    (reverseOpEquiv D q).symm x = unop (reverseOpEquiv D q (unop x)) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_symm, AlgEquiv.ofAlgHom_apply, AlgHom.opComm_apply_apply]

@[simp] theorem reverseOpEquiv_unop_reverseOpEquiv (x : U) :
    reverseOpEquiv D q (unop (reverseOpEquiv D q x)) = op x := by
  simpa only [reverseOpEquiv_symm_apply, unop_op] using (reverseOpEquiv D q).apply_symm_apply (op x)

/-- The anti-involution `σ` of `U` fixing every `Eᵢ` and `Fᵢ` and sending `K_y` to `K_(-y)`, as a
linear automorphism of `U`; it reverses products (`reverse_mul`). -/
def reverse : U ≃ₗ[K] U :=
  (reverseOpEquiv D q).toLinearEquiv.trans (opLinearEquiv K).symm

theorem reverse_apply (x : U) : reverse D q x = unop (reverseOpEquiv D q x) := (rfl)

@[simp] theorem reverse_mul (x y : U) : reverse D q (x * y) = reverse D q y * reverse D q x := by
  simp [reverse_apply]

@[simp] theorem reverse_one : reverse D q 1 = 1 := by simp [reverse_apply]

@[simp] theorem reverse_algebraMap (c : K) : reverse D q (algebraMap K U c) = algebraMap K U c := by
  simp [reverse_apply]

@[simp] theorem reverse_e (i : ι) : reverse D q (e D q i) = e D q i := by simp [reverse_apply]

@[simp] theorem reverse_f (i : ι) : reverse D q (f D q i) = f D q i := by simp [reverse_apply]

@[simp] theorem reverse_k (y : Y) : reverse D q (k D q y) = k D q (-y) := by simp [reverse_apply]

@[simp] theorem reverse_simpleK (i : ι) : reverse D q (simpleK D q i) = simpleKInv D q i := by
  simp [reverse_apply]

@[simp] theorem reverse_simpleKInv (i : ι) : reverse D q (simpleKInv D q i) = simpleK D q i := by
  simp [reverse_apply]

/-- The anti-involution `reverse` commutes with taking divided powers. -/
@[simp] theorem reverse_quantumDividedPower (p : K) (x : U) (n : ℕ) :
    reverse D q (quantumDividedPower p x n) = quantumDividedPower p (reverse D q x) n := by
  simp [reverse_apply]

@[simp] theorem reverse_reverse (x : U) : reverse D q (reverse D q x) = x := by
  simp [reverse_apply]

theorem reverse_involutive : Function.Involutive (reverse D q) := reverse_reverse D q

@[simp] theorem reverse_symm : (reverse D q).symm = reverse D q :=
  LinearEquiv.ext fun x => (reverse D q).symm_apply_eq.2 (reverse_reverse D q x).symm

/-- The anti-involution `reverse` commutes with the Chevalley involution. -/
theorem reverse_chevalleyInvolution (u : U) :
    reverse D q (chevalleyInvolution D q u) = chevalleyInvolution D q (reverse D q u) := by
  have h : ((reverseOpEquiv D q).toAlgHom).comp (chevalleyInvolution D q).toAlgHom =
      (AlgHom.op (chevalleyInvolution D q).toAlgHom).comp (reverseOpEquiv D q).toAlgHom := by
    apply hom_ext <;> intro <;> simp
  simpa [reverse_apply] using congrArg MulOpposite.unop (DFunLike.congr_fun h u)

variable {D q} in
/-- Word reversal preserves the subalgebra generated by a set if it sends every element of the set
into this subalgebra. -/
theorem reverse_mem_adjoin {s : Set U} (hs : ∀ x ∈ s, reverse D q x ∈ Algebra.adjoin K s) {x : U}
    (hx : x ∈ Algebra.adjoin K s) : reverse D q x ∈ Algebra.adjoin K s := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap c => rw [reverse_algebraMap]; exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [reverse_mul]; exact Subalgebra.mul_mem _ hy hx

end Reversal

end Presentation

section Functoriality

variable {ι X Y X' Y' X'' Y'' K : Type*}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  [AddCommGroup X''] [AddCommGroup Y''] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'} {D'' : CartanDatum ι X'' Y''}

/-- A morphism of Cartan data `φ : CartanDatum.Hom D D'` induces a `K`-algebra homomorphism
`QuantizedEnvelopingAlgebra D q →ₐ[K] QuantizedEnvelopingAlgebra D' q` sending `Eᵢ ↦ Eᵢ`,
`Fᵢ ↦ Fᵢ`, and `K_y ↦ K_(φ y)`. -/
noncomputable def map (φ : CartanDatum.Hom D D') (q : K) :
    QuantizedEnvelopingAlgebra D q →ₐ[K] QuantizedEnvelopingAlgebra D' q :=
  lift
    { e := e D' q, f := f D' q, k := fun y => k D' q (φ.toLinearMap y)
      k_zero := by simp
      k_mul_k := fun y z => by rw [k_mul_k, map_add]
      conjugate_e := fun y i => by rw [map_neg, k_mul_e_mul_k_neg, φ.pairing_root_map]
      conjugate_f := fun y i => by rw [map_neg, k_mul_f_mul_k_neg, φ.pairing_root_map]
      commutator_self := fun i => by
        rw [e_mul_f_sub_f_mul_e_self, φ.symmetrizer_eq, map_neg, φ.map_simpleTorus,
          simpleK_def, simpleKInv_def]
      commutator_ne := e_mul_f_sub_f_mul_e_of_ne D' q
      radical_e := fun x hx =>
        freeAlgebraLift_e_eq_zero_of_mem_halfRadical (by rwa [φ.cartanBraiding_eq])
      radical_f := fun x hx =>
        freeAlgebraLift_f_eq_zero_of_mem_halfRadical (by rwa [φ.cartanBraiding_eq]) }

@[simp] theorem map_e (φ : CartanDatum.Hom D D') (q : K) (i : ι) :
    map φ q (e D q i) = e D' q i := lift_e _ i
@[simp] theorem map_f (φ : CartanDatum.Hom D D') (q : K) (i : ι) :
    map φ q (f D q i) = f D' q i := lift_f _ i
@[simp] theorem map_k (φ : CartanDatum.Hom D D') (q : K) (y : Y) :
    map φ q (k D q y) = k D' q (φ.toLinearMap y) := lift_k _ y
@[simp] theorem map_simpleK (φ : CartanDatum.Hom D D') (q : K) (i : ι) :
    map φ q (simpleK D q i) = simpleK D' q i := by
  rw [simpleK_def, map_k, φ.map_simpleTorus, ← simpleK_def]
@[simp] theorem map_simpleKInv (φ : CartanDatum.Hom D D') (q : K) (i : ι) :
    map φ q (simpleKInv D q i) = simpleKInv D' q i := by
  rw [simpleKInv_def, map_k, map_neg, φ.map_simpleTorus, ← simpleKInv_def]
@[simp] theorem map_normalizedE (φ : CartanDatum.Hom D D') (q : K) (i : ι) :
    map φ q (normalizedE D q i) = normalizedE D' q i := by
  rw [normalizedE_def, map_mul, map_simpleKInv, map_e, ← normalizedE_def]
@[simp] theorem map_normalizedF (φ : CartanDatum.Hom D D') (q : K) (i : ι) :
    map φ q (normalizedF D q i) = normalizedF D' q i := by
  rw [normalizedF_def, map_mul, map_f, map_simpleK, ← normalizedF_def]
@[simp] theorem map_id (D : CartanDatum ι X Y) (q : K) :
    map (CartanDatum.Hom.id D) q = AlgHom.id K (QuantizedEnvelopingAlgebra D q) := by ext <;> simp
theorem map_comp (ψ : CartanDatum.Hom D' D'') (φ : CartanDatum.Hom D D') (q : K) :
    map (ψ.comp φ) q = (map ψ q).comp (map φ q) := by ext <;> simp

/-- A morphism of Cartan data identifies the half algebras of the two data, by `θᵢ ↦ θᵢ`: they are
quotients of the free algebra by the same ideal. -/
noncomputable def halfEquiv (φ : CartanDatum.Hom D D') (q : K) :
    Half (cartanBraiding D q) (cartanBraiding_symm D q) ≃ₐ[K]
      Half (cartanBraiding D' q) (cartanBraiding_symm D' q) :=
  Ideal.quotientEquivAlgOfEq K <| Ideal.ext fun x => by
    simp only [mem_halfIdeal, φ.cartanBraiding_eq]

@[simp] theorem halfEquiv_halfMk (φ : CartanDatum.Hom D D') (q : K) (x : FreeAlgebra K ι) :
    halfEquiv φ q (halfMk _ (cartanBraiding_symm D q) x) =
      halfMk _ (cartanBraiding_symm D' q) x := by
  simp only [halfEquiv, halfMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.quotientEquivAlgOfEq_mk]

@[simp] theorem halfEquiv_generator (φ : CartanDatum.Hom D D') (q : K) (i : ι) :
    halfEquiv φ q (halfGenerator _ (cartanBraiding_symm D q) i) =
      halfGenerator _ (cartanBraiding_symm D' q) i := by
  rw [← halfMk_ι, halfEquiv_halfMk, halfMk_ι]

/-- The identification of the half algebras commutes with the rescaling of the generators. -/
@[simp] theorem halfEquiv_halfScale (φ : CartanDatum.Hom D D') (q : K) (c : ι → K)
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    halfEquiv φ q (halfScale _ _ c x) = halfScale _ _ c (halfEquiv φ q x) := by
  have h : (halfEquiv φ q).toAlgHom.comp (halfScale _ _ c) =
      (halfScale _ _ c).comp (halfEquiv φ q).toAlgHom :=
    half_algHom_ext_generators _ _ fun i => by simp
  exact DFunLike.congr_fun h x

@[simp] theorem map_negativeHalf (φ : CartanDatum.Hom D D') (q : K)
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    map φ q (negativeHalf D q x) = negativeHalf D' q (halfEquiv φ q x) := by
  have h : (map φ q).comp (negativeHalf D q) = (negativeHalf D' q).comp (halfEquiv φ q).toAlgHom :=
    half_algHom_ext_generators _ _ fun i => by simp
  exact DFunLike.congr_fun h x

@[simp] theorem map_positiveHalf (φ : CartanDatum.Hom D D') (q : K)
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    map φ q (positiveHalf D q x) = positiveHalf D' q (halfEquiv φ q x) := by
  have h : (map φ q).comp (positiveHalf D q) = (positiveHalf D' q).comp (halfEquiv φ q).toAlgHom :=
    half_algHom_ext_generators _ _ fun i => by simp
  exact DFunLike.congr_fun h x

/-- The map of a morphism of Cartan data restricts to `K[φ]` on the torus. -/
@[simp] theorem map_torusAlgHom (φ : CartanDatum.Hom D D') (q : K) (a : AddMonoidAlgebra K Y) :
    map φ q (torusAlgHom D q a) = torusAlgHom D' q
      (AddMonoidAlgebra.mapDomainAlgHom K K φ.toLinearMap.toAddMonoidHom a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single y r => simp

/-- The image of `map φ q` is generated by the `Eᵢ`, the `Fᵢ` and the `K_y'` with `y'` in the image
of `φ`. -/
theorem range_map (φ : CartanDatum.Hom D D') (q : K) : (map φ q).range =
    Algebra.adjoin K (Set.range (e D' q) ∪ Set.range (f D' q) ∪
      k D' q '' (LinearMap.range φ.toLinearMap)) := by
  rw [← Algebra.map_top, ← adjoin_range_generator, AlgHom.map_adjoin]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i | i | y, rfl⟩, rfl⟩
    · exact Or.inl (Or.inl ⟨i, by rw [← e_def, map_e]⟩)
    · exact Or.inl (Or.inr ⟨i, by rw [← f_def, map_f]⟩)
    · exact Or.inr ⟨_, ⟨y, rfl⟩, by rw [← k_def, map_k]⟩
  · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨_, ⟨y, rfl⟩, rfl⟩)
    · exact ⟨_, ⟨.e i, rfl⟩, by rw [← e_def, map_e]⟩
    · exact ⟨_, ⟨.f i, rfl⟩, by rw [← f_def, map_f]⟩
    · exact ⟨_, ⟨.k y, rfl⟩, by rw [← k_def, map_k]⟩

end Functoriality

end QuantizedEnvelopingAlgebra


end TauCeti
