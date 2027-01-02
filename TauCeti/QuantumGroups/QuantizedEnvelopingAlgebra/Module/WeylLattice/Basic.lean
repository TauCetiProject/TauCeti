/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.Module.Submodule.RestrictScalars
import TauCeti.LinearAlgebra.LinearIndependent.DividedPowerWord
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions
import TauCeti.LinearAlgebra.Span.Semilinear
import TauCeti.LinearAlgebra.Span.UnitsSMul
import TauCeti.Order.CompactlyGenerated
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IntegralForm
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.DirectSum.Internal

/-!
# The lattices `V_A(λ) = U_A · v_λ`

Let `A = ℤ[v, v⁻¹]` and let `K` be a field with an `A`-algebra structure, for instance `ℚ(v)`; write
`v` also for its image in `K`. For a Cartan datum `D` and a weight `λ ∈ X`, let `V(λ)` be the
highest-weight module `IrreducibleIntegrable D v λ` over `U_v`, with highest vector `v_λ`, and let
`U_A = integralForm D K` be Lusztig's integral form. The **Weyl lattice** `V_A(λ)` is the
`U_A`-submodule `U_A · v_λ` of `V(λ)` (Lusztig, *Quantum groups at roots of 1*, §1;
Andersen–Polo–Wen, §1.20).

For every `v`, `V_A(λ) = Σ_μ V_A(λ)_μ` with `V_A(λ)_μ = V_A(λ) ∩ V(λ)_μ` (`weylLatticeWeight`,
`iSup_weylLatticeWeight`), and `[K_y; c choose m]` acts on `V_A(λ)_μ` by the Laurent Gaussian
`[⟨μ, y⟩ + c choose m]_v` when `[m]_v! ≠ 0` (`toralBinomial_smul_of_mem_weylLatticeWeight`).
A vector of `V_A(λ)` has weight `ν` exactly when every `K_y ∈ U_A` acts on it by `v^⟨ν, y⟩`
(`coe_weylLattice_mem_weightSpace_iff`).

For every `v`, `V_A(λ) = U_A^- · v_λ` (`mem_weylLattice_iff_negative`), and `V_A(λ)` is the span of
the vectors `F_(i₁)^(n₁) ⋯ F_(iₖ)^(nₖ) v_λ` (`restrictScalars_weylLattice_eq_span`): that span is
stable under the generators of `U_A`, by Lusztig's formula for `Eᵢ^(a) Fᵢ^(b)`. So the `A`-linear
map `U_A^- → V_A(λ)`, `x ↦ x v_λ` (`negativeOrbit`), is surjective (`negativeOrbit_surjective`).

When `v` is not a root of unity:

* the sum of the `V_A(λ)_μ` is direct (`iSupIndep_weylLatticeWeight`), which gives an internal
  grading of the `A`-module `V_A(λ)` (`weylLatticeGrading`);
* `V_A(λ)_μ` is spanned by the vectors `F_(i₁)^(n₁) ⋯ F_(iₖ)^(nₖ) v_λ` with every `nⱼ > 0` and
  `n₁ α_(i₁) + ⋯ + nₖ α_(iₖ) = λ - μ` (`weylLatticeWeight_eq_span`). There are finitely many such
  words, as the simple roots are linearly independent, so `V_A(λ)_μ` is finitely generated
  (`fg_weylLatticeWeight`), and `V_A(λ)_λ = A v_λ` (`weylLatticeWeight_self`);
* `V_A(λ)` is finitely generated over `A` if `V(λ)` is finite-dimensional (`fg_weylLattice`);
* `K_y`, `[K_y; c choose n]` and `[Kᵢ; 0 choose n]` act on `V_A(λ)_μ` by scalars from `A`
  (`k_smul_of_mem_weylLatticeGrading_piece`, `toralBinomial_smul_of_mem_weylLatticeGrading_piece`,
  `simpleToralBinomial_smul_of_mem_weylLatticeGrading_piece`), and `Eᵢ^(r)`, `Fᵢ^(r)` shift the
  weight by `r αᵢ`, `-r αᵢ` (`quantumDividedPower_e_smul_mem_weylLatticeGrading_piece`,
  `quantumDividedPower_f_smul_mem_weylLatticeGrading_piece`).

The words `f_(i₁)^(n₁) ⋯ f_(iₖ)^(nₖ)` in the divided powers of Kashiwara's generators `fᵢ = Fᵢ Kᵢ`,
applied to `v_λ`, span `V_A(λ)` over `A` for every `v`
(`restrictScalars_weylLattice_eq_span_normalizedF`). When `v` is not a root of unity, those with
every `nⱼ > 0` which lower weights by `λ - μ` span `V_A(λ)_μ`
(`weylLatticeWeight_eq_span_normalizedF`). So let `g : V(λ) → V(μ)` be semilinear along an
endomorphism `σ` of `K` and along an endomorphism `τ` of `U_v`. Then `g` maps `V_A(λ)` into `V_A(μ)`
if `σ` preserves the image of `A` in `K`, `g` maps `v_λ` into `V_A(μ)` and `τ` maps the `fᵢ^(n)`
into `U_A` (`map_mem_weylLattice`).

For every `v`, the highest vector `weylLatticeHighestVector` of `V_A(λ)` is killed by `Eᵢ^(r)` for
`r > 0` and by `Fᵢ^(n)` for `n > max(⟨λ, hᵢ⟩, 0)`
(`quantumDividedPower_e_succ_smul_weylLatticeHighestVector_eq_zero`,
`quantumDividedPower_f_smul_weylLatticeHighestVector_eq_zero`).

When `A → K` is injective, `V(λ)` and so each `V_A(λ)_μ` is torsion-free over `A`, and for `λ`
dominant `V_A(λ)_λ` is free of rank one on `v_λ` (`weylLatticeHighestPieceEquiv`), with coordinate
functional `weylLatticeHighestCoordinate` on `V_A(λ)`: its value at `w`, times `v_λ`, is the
component of `w` of weight `λ` (`weylLatticeHighestCoordinate_smul_weylLatticeHighestVector`). When
`K` is the field of fractions of `A`, `K ⊗_A V_A(λ) ≅ V(λ)` (`weylLatticeBaseChangeEquiv`). For
every commutative `A`-algebra `R`, `R ⊗_A V_A(λ)` is an `R ⊗_A U_A`-module by
`TauCeti.CentralBaseChange.module`.

Checks: `V_A(0) = A v_0` for every `K` (`weylLattice_zero`). When `A → K` is injective, `U_A` acts
on `V_A(0)` by its counit (`smul_eq_integralFormCounit_smul_of_mem_weylLattice_zero`), and in rank
one, with `⟨λ, hᵢ⟩ = n ≥ 0`, `V_A(λ)` is free over `A` with basis `Fᵢ^(j) v_λ`, `0 ≤ j ≤ n`, for
every pair of lattices `X`, `Y` (`weylLatticeBasisOfSubsingleton`, and
`weylLatticeModuleBasisOfSubsingleton` for `V_A(λ)` as a `U_A`-module), with examples for `A₁` on
`X = ℤω` and on `X = ℤω ⊕ ℤ`. When `⟨λ, hᵢ⟩ = 0` for every `i`, in particular for every `λ ∈ X`
when there are no simple roots, `V_A(λ) = A v_λ` for every `K`
(`weylLattice_eq_span_of_coweight_eq_zero`), which is free of rank one when `A → K` is injective
(`weylLatticeEquivOfCoweightEqZero`). The weight is retained by the action of `U_A`: when `v` is not
a root of unity and `⟨μ, hᵢ⟩ = 0` for every `i`, a nonzero `U_A`-linear map `V_A(λ) → V_A(μ)` exists
only for `λ = μ` (`eq_of_linearMap_weylLattice_ne_zero_of_coweight_eq_zero`).

Freeness of `V_A(λ)` in general finite type is not proved here: it needs the upper bound on the
fibre dimensions at every maximal ideal of `A`, for instance from global bases. The ranks of the
weight pieces are computed in `Module/WeylLattice/Rank.lean` (`finrank_weylLatticeGrading_piece`).

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113.
* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59, §1.20 and Proposition 1.22.
-/

public section

open LaurentPolynomial Module
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K
local notation "U" => QuantizedEnvelopingAlgebra D (laurentParameter K)

/-! ### The lattice -/

/-- The actions of `A` and `U_A` on `V(λ)` are compatible. This is stated to speed up instance
search, which finds it only after long failed attempts and needs it for the `A`-module `V_A(λ)`. -/
instance {lam : X} :
    IsScalarTower ℤ[T;T⁻¹] (integralForm D K) (IrreducibleIntegrable D v lam) :=
  inferInstance

variable (D K) in
/-- The **Weyl lattice** `V_A(λ) = U_A · v_λ` in the highest-weight module `V(λ)` over `K`, the
`U_A`-submodule generated by the highest vector. -/
noncomputable def weylLattice (lam : X) :
    Submodule (integralForm D K) (IrreducibleIntegrable D v lam) :=
  Submodule.span (integralForm D K) {highestVector D v lam}

variable {lam : X}

variable (D K lam) in
theorem weylLattice_def :
    weylLattice D K lam = Submodule.span (integralForm D K) {highestVector D v lam} :=
  (rfl)

@[simp]
theorem highestVector_mem_weylLattice : highestVector D v lam ∈ weylLattice D K lam :=
  Submodule.subset_span rfl

/-- The elements of `V_A(λ)` are the `x v_λ`, `x ∈ U_A`. -/
theorem mem_weylLattice_iff {w : IrreducibleIntegrable D v lam} :
    w ∈ weylLattice D K lam ↔ ∃ x ∈ integralForm D K, x • highestVector D v lam = w := by
  rw [weylLattice, Submodule.mem_span_singleton]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, x.property, hx⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩

theorem smul_mem_weylLattice {x : U} (hx : x ∈ integralForm D K) {w : IrreducibleIntegrable D v lam}
    (hw : w ∈ weylLattice D K lam) : x • w ∈ weylLattice D K lam :=
  (weylLattice D K lam).smul_mem ⟨x, hx⟩ hw

variable (D K lam) in
/-- The highest vector `v_λ`, as an element of `V_A(λ)`. -/
noncomputable def weylLatticeHighestVector : weylLattice D K lam :=
  ⟨highestVector D v lam, highestVector_mem_weylLattice⟩

@[simp]
theorem coe_weylLatticeHighestVector :
    (weylLatticeHighestVector D K lam : IrreducibleIntegrable D v lam) = highestVector D v lam :=
  (rfl)

/-- `V_A(λ)` is generated by `v_λ` over `U_A`. -/
@[simp]
theorem span_weylLatticeHighestVector :
    Submodule.span (integralForm D K) {weylLatticeHighestVector D K lam} = ⊤ := by
  refine eq_top_iff.mpr fun ⟨w, hw⟩ _ => ?_
  obtain ⟨x, hx, rfl⟩ := mem_weylLattice_iff.mp hw
  exact Submodule.mem_span_singleton.mpr
    ⟨⟨x, hx⟩, Subtype.ext (by
      rw [Submodule.coe_smul, coe_weylLatticeHighestVector, Subalgebra.smul_def])⟩

/-- `Eᵢ^(r) v_λ = 0` in `V_A(λ)` for `r > 0`. -/
theorem quantumDividedPower_e_succ_smul_weylLatticeHighestVector_eq_zero (i : ι) (r : ℕ) :
    (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i (r + 1)⟩ :
      integralForm D K) • weylLatticeHighestVector D K lam = 0 :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, coe_weylLatticeHighestVector, Subalgebra.smul_def,
      ZeroMemClass.coe_zero]
    exact quantumDividedPower_e_succ_smul_eq_zero (e_smul_highestVector i) r _

/-- `Fᵢ^(n) v_λ = 0` in `V_A(λ)` for `n > max(⟨λ, hᵢ⟩, 0)`. -/
theorem quantumDividedPower_f_smul_weylLatticeHighestVector_eq_zero {i : ι} {n : ℕ}
    (hn : (D.coweight lam i).toNat < n) :
    (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i n⟩ : integralForm D K) •
      weylLatticeHighestVector D K lam = 0 :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, coe_weylLatticeHighestVector, Subalgebra.smul_def,
      ZeroMemClass.coe_zero]
    exact quantumDividedPower_smul_eq_zero_of_le (f_pow_toNat_succ_smul_highestVector_eq_zero i)
      hn _

/-! ### Generation by the negative part -/

/-- Let `S` be stable under the `Fⱼ^(n)` and the `[Kⱼ; c choose m]`, and let `Eᵢ^(a) w ∈ S` for
every `a`. Then `Eᵢ^(a) Fⱼ^(b) w ∈ S` for all `a`, `j` and `b`. -/
private theorem e_smul_cons_mem {S : Submodule ℤ[T;T⁻¹] (IrreducibleIntegrable D v lam)} (i : ι)
    (p : ι × ℕ) (a : ℕ) {w : IrreducibleIntegrable D v lam}
    (hf : ∀ i n, ∀ x ∈ S, quantumDividedPower (v ^ D.symmetrizer i) (f D v i) n • x ∈ S)
    (hT : ∀ i c m, ∀ x ∈ S,
      toralBinomial D v (v ^ D.symmetrizer i) (D.simpleTorus i) c m • x ∈ S)
    (he : ∀ a, quantumDividedPower (v ^ D.symmetrizer i) (e D v i) a • w ∈ S) :
    quantumDividedPower (v ^ D.symmetrizer i) (e D v i) a •
      quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2 • w ∈ S := by
  obtain ⟨j, b⟩ := p
  rw [← mul_smul]
  by_cases hij : i = j
  · subst hij
    by_cases hq : quantumFactorial (v ^ D.symmetrizer i) (max a b) = 0
    · have h0 : quantumDividedPower (v ^ D.symmetrizer i) (e D v i) a *
          quantumDividedPower (v ^ D.symmetrizer i) (f D v i) b = 0 := by
        rcases max_choice a b with h | h <;> rw [h] at hq <;> simp [quantumDividedPower_def, hq]
      rw [h0, zero_smul]
      exact zero_mem S
    · rw [quantumDividedPower_e_mul_quantumDividedPower_f i a b hq, Finset.sum_smul]
      refine sum_mem fun t _ => ?_
      rw [mul_smul, mul_smul]
      exact hf _ _ _ (hT _ _ _ _ (he _))
  · rw [quantumDividedPower_e_mul_quantumDividedPower_f_of_ne hij, mul_smul]
    exact hf _ _ _ (he a)

/-- For every `v`, `V_A(λ)` is contained in the `A`-span of the words in the `Fᵢ^(n)` on `v_λ`. -/
private theorem weylLattice_le_span_word :
    (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] ≤ Submodule.span ℤ[T;T⁻¹]
      (Set.range fun l : List (ι × ℕ) => (l.map fun p =>
        quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2).prod •
          highestVector D v lam) := by
  set word := fun l : List (ι × ℕ) => (l.map fun p =>
    quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2).prod • highestVector D v lam
  set S := Submodule.span ℤ[T;T⁻¹] (Set.range word)
  have hcons (p : ι × ℕ) (l : List (ι × ℕ)) : word (p :: l) =
      quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2 • word l := by
    simp only [word, List.map_cons, List.prod_cons, mul_smul]
  have hS {x : U} (h : ∀ l, x • word l ∈ S) : ∀ w ∈ S, x • w ∈ S := fun w hw =>
    (Submodule.image_span_subset ((DistribSMul.toLinearMap K _ x).restrictScalars ℤ[T;T⁻¹]) _ S).2
      (Set.forall_mem_range.2 h) (Set.mem_image_of_mem _ hw)
  have hscalar {x : U}
      (h : ∀ mu, ∀ w ∈ weightSpace D v (IrreducibleIntegrable D v lam) mu,
        ∃ a : ℤ[T;T⁻¹], x • w = a • w) : ∀ w ∈ S, x • w ∈ S := hS fun l => by
    obtain ⟨a, ha⟩ := h _ _ (list_prod_quantumDividedPower_f_smul_mem_weightSpace
      highestVector_mem_weightSpace (fun i => v ^ D.symmetrizer i) l)
    exact Set.mem_of_eq_of_mem ha (S.smul_mem a (Submodule.subset_span ⟨l, rfl⟩))
  have hf (i : ι) (n : ℕ) := hS (x := quantumDividedPower (v ^ D.symmetrizer i) (f D v i) n)
    fun l => Submodule.subset_span ⟨(i, n) :: l, hcons (i, n) l⟩
  have hsimple (i : ι) (c : ℤ) (m : ℕ) :
      ∀ w ∈ S, toralBinomial D v (v ^ D.symmetrizer i) (D.simpleTorus i) c m • w ∈ S :=
    hscalar fun _ _ hw => by
      rw [D.simpleTorus_def]
      exact (exists_toralBinomial_pow_smul_eq hw (D.symmetrizer i) (D.coroot i) c m).imp
        fun a ha => ha.trans (algebraMap_smul K a _)
  have htorus {x : U} (hx : x ∈ integralFormTorus D K) :=
    hscalar (x := x) fun _ _ hw => (exists_smul_eq_of_mem_integralFormTorus hw hx).imp
      fun a ha => ha.trans (algebraMap_smul K a _)
  -- For the `Eᵢ^(a)` use Lusztig's formula for `Eᵢ^(a) Fᵢ^(b)`. It needs `[max(a, b)]! ≠ 0`, and
  -- otherwise `Eᵢ^(a) = 0` or `Fᵢ^(b) = 0`.
  have he (i : ι) (a : ℕ) (l : List (ι × ℕ)) :
      quantumDividedPower (v ^ D.symmetrizer i) (e D v i) a • word l ∈ S := by
    induction l generalizing a with
    | nil =>
      cases a with
      | zero => simpa using Submodule.subset_span (Set.mem_range_self (f := word) [])
      | succ a => simp [word, quantumDividedPower_e_succ_smul_eq_zero (e_smul_highestVector i)]
    | cons p l ih => rw [hcons]; exact e_smul_cons_mem i p a hf hsimple ih
  intro w hw
  obtain ⟨x, hx, rfl⟩ := mem_weylLattice_iff.mp hw
  exact smul_mem_of_mem_integralForm S ((integralFormGenerators_subset_iff D K).mpr
    ⟨fun i n => hS (he i n), hf, fun y => htorus (k_mem_integralFormTorus D y),
      fun i n => by rw [simpleToralBinomial_def]; exact hsimple i 0 n,
      fun y c n => htorus (toralBinomial_mem_integralFormTorus D y c n)⟩) hx
    (Submodule.subset_span ⟨[], by simp [word]⟩)

variable (D K lam) in
/-- **`V_A(λ)` is spanned by the words in the `Fᵢ^(n)` on `v_λ`** over `A = ℤ[v, v⁻¹]`, for
every `v`. -/
theorem restrictScalars_weylLattice_eq_span :
    (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] = Submodule.span ℤ[T;T⁻¹]
      (Set.range fun l : List (ι × ℕ) => (l.map fun p =>
        quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2).prod •
          highestVector D v lam) := by
  refine le_antisymm weylLattice_le_span_word (Submodule.span_le.2 ?_)
  rintro _ ⟨l, rfl⟩
  rw [SetLike.mem_coe, Submodule.restrictScalars_mem]
  refine smul_mem_weylLattice (list_prod_mem fun x hx => ?_) highestVector_mem_weylLattice
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  exact quantumDividedPower_f_mem_integralForm p.1 p.2

/-- **`V_A(λ) = U_A^- · v_λ`**, for every `v`: the elements of `V_A(λ)` are the `x v_λ` with `x` in
the negative part `U_A^-` of the integral form. -/
theorem mem_weylLattice_iff_negative {w : IrreducibleIntegrable D v lam} :
    w ∈ weylLattice D K lam ↔
      ∃ x ∈ integralFormNegative D K, x • highestVector D v lam = w := by
  refine ⟨fun hw => ?_, fun ⟨x, hx, h⟩ =>
    mem_weylLattice_iff.mpr ⟨x, integralFormNegative_le_integralForm D K hx, h⟩⟩
  let φ := (LinearMap.toSpanSingleton U _ (highestVector D v lam)).restrictScalars ℤ[T;T⁻¹]
  suffices h : (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] ≤
      (Subalgebra.toSubmodule (integralFormNegative D K)).map φ from Submodule.mem_map.1 (h hw)
  refine weylLattice_le_span_word.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨l, rfl⟩
  refine Submodule.mem_map.2 ⟨_, Subalgebra.list_prod_mem _ fun x hx => ?_, rfl⟩
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  exact quantumDividedPower_f_mem_integralFormNegative p.1 p.2

variable (D K lam) in
/-- The `A`-linear map `U_A^- → V_A(λ)`, `x ↦ x v_λ`. -/
noncomputable def negativeOrbit : integralFormNegative D K →ₗ[ℤ[T;T⁻¹]] weylLattice D K lam :=
  (Subalgebra.inclusion (integralFormNegative_le_integralForm D K)).toLinearMap.smulRight
    (weylLatticeHighestVector D K lam)

@[simp]
theorem negativeOrbit_apply (x : integralFormNegative D K) :
    negativeOrbit D K lam x =
      Subalgebra.inclusion (integralFormNegative_le_integralForm D K) x •
        weylLatticeHighestVector D K lam := by
  simp [negativeOrbit]

/-- The value of `negativeOrbit` at `x`, as an element of `V(λ)`, is `x v_λ`. -/
theorem coe_negativeOrbit (x : integralFormNegative D K) :
    (negativeOrbit D K lam x : IrreducibleIntegrable D v lam) =
      (x : U) • highestVector D v lam := by
  rw [negativeOrbit_apply, Submodule.coe_smul, coe_weylLatticeHighestVector, Subalgebra.smul_def,
    Subalgebra.coe_inclusion]

variable (D K lam) in
/-- The map `U_A^- → V_A(λ)`, `x ↦ x v_λ`, is surjective, for every `v`. -/
theorem negativeOrbit_surjective : Function.Surjective (negativeOrbit D K lam) := by
  intro w
  obtain ⟨x, hx, h⟩ := mem_weylLattice_iff_negative.1 w.property
  exact ⟨⟨x, hx⟩, Subtype.ext ((coe_negativeOrbit _).trans h)⟩

/-- An `A`-submodule of `V(λ)` containing the vectors `F_(i₁)^(n₁) ⋯ F_(iₖ)^(nₖ) v_λ` with `nⱼ > 0`
contains `V_A(λ)`. -/
private theorem weylLattice_le_of_forall_word
    {N : Submodule ℤ[T;T⁻¹] (IrreducibleIntegrable D v lam)}
    (hN : ∀ l : List (ι × ℕ), (∀ p ∈ l, 0 < p.2) → (l.map fun p =>
      quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2).prod • highestVector D v lam ∈
        N) :
    (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] ≤ N := by
  refine weylLattice_le_span_word.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨l, rfl⟩
  -- The letters `Fᵢ^(0) = 1` can be left out.
  have h : (l.map fun p => quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2).prod =
      ((l.filter (0 < ·.2)).map fun p =>
        quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2).prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rcases Nat.eq_zero_or_pos p.2 with hp | hp <;> simp [hp, ih]
  simp only [h]
  exact hN _ (by simp)

/-! ### The weight decomposition -/

variable (D K) in
/-- The weight piece `V_A(λ)_μ = V_A(λ) ∩ V(λ)_μ`, an `ℤ[v, v⁻¹]`-submodule of `V(λ)`. -/
noncomputable def weylLatticeWeight (lam mu : X) :
    Submodule ℤ[T;T⁻¹] (IrreducibleIntegrable D v lam) :=
  (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] ⊓
    (weightSpace D v (IrreducibleIntegrable D v lam) mu).restrictScalars ℤ[T;T⁻¹]

variable (D K) in
theorem weylLatticeWeight_def (lam mu : X) :
    weylLatticeWeight D K lam mu = (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] ⊓
      (weightSpace D v (IrreducibleIntegrable D v lam) mu).restrictScalars ℤ[T;T⁻¹] :=
  (rfl)

@[simp]
theorem mem_weylLatticeWeight {mu : X} {w : IrreducibleIntegrable D v lam} :
    w ∈ weylLatticeWeight D K lam mu ↔
      w ∈ weylLattice D K lam ∧ w ∈ weightSpace D v (IrreducibleIntegrable D v lam) mu :=
  Iff.rfl

/-- **`V_A(λ) = Σ_μ V_A(λ)_μ`**, for every parameter `v`: the sum contains `v_λ` and is stable
under the generators of `U_A`, which map weight vectors to weight vectors. -/
theorem iSup_weylLatticeWeight :
    ⨆ mu, weylLatticeWeight D K lam mu = (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] := by
  refine le_antisymm (iSup_le fun mu => inf_le_left) fun w hw => ?_
  obtain ⟨x, hx, rfl⟩ := mem_weylLattice_iff.mp hw
  -- An element of `U_A` mapping weight vectors to weight vectors preserves the sum.
  have hstable {g : U} (hg : g ∈ integralForm D K)
      (hwt : ∀ mu, ∀ w ∈ weightSpace D v (IrreducibleIntegrable D v lam) mu,
        ∃ nu, g • w ∈ weightSpace D v (IrreducibleIntegrable D v lam) nu) :
      ∀ w ∈ ⨆ mu, weylLatticeWeight D K lam mu, g • w ∈ ⨆ mu, weylLatticeWeight D K lam mu := by
    intro w hw
    induction hw using Submodule.iSup_induction' with
    | mem mu w hw =>
      obtain ⟨nu, hnu⟩ := hwt mu w hw.2
      exact Submodule.mem_iSup_of_mem nu ⟨smul_mem_weylLattice hg hw.1, hnu⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add w w' _ _ h h' => rw [smul_add]; exact add_mem h h'
  refine smul_mem_of_mem_integralForm _ ((integralFormGenerators_subset_iff D K).mpr
    ⟨fun i n => ?_, fun i n => ?_, fun y => ?_, fun i n => ?_, fun y c n => ?_⟩) hx
    (Submodule.mem_iSup_of_mem lam ⟨highestVector_mem_weylLattice, highestVector_mem_weightSpace⟩)
  · exact hstable (quantumDividedPower_e_mem_integralForm i n) fun mu w hw =>
      ⟨_, quantumDividedPower_e_smul_mem_weightSpace hw i n _⟩
  · exact hstable (quantumDividedPower_f_mem_integralForm i n) fun mu w hw =>
      ⟨_, quantumDividedPower_f_smul_mem_weightSpace hw i n _⟩
  · exact hstable (k_mem_integralForm y) fun mu w hw =>
      ⟨mu, by rw [mem_weightSpace.mp hw y]; exact Submodule.smul_mem _ _ hw⟩
  · exact hstable (simpleToralBinomial_mem_integralForm i n) fun mu w hw =>
      ⟨mu, by rw [simpleToralBinomial_def]; exact toralBinomial_smul_mem_weightSpace hw _ _ _ _⟩
  · exact hstable (toralBinomial_mem_integralForm y c n) fun mu w hw =>
      ⟨mu, toralBinomial_smul_mem_weightSpace hw _ _ _ _⟩

/-- **The weight pieces are independent**, when `v` is not a root of unity: together with
`iSup_weylLatticeWeight`, `V_A(λ) = ⊕_μ V_A(λ)_μ`. -/
theorem iSupIndep_weylLatticeWeight (hv : IsGenericQuantumParameter v) :
    iSupIndep (weylLatticeWeight D K lam) :=
  ((Submodule.iSupIndep_restrictScalars_iff ℤ[T;T⁻¹]).mpr (iSupIndep_weightSpace hv)).mono
    fun _ => inf_le_right

/-- **The toral binomials on `V_A(λ)_μ`**: `[K_y; c choose m]` acts on a vector of weight `μ` by
the Laurent Gaussian `[⟨μ, y⟩ + c choose m]_v`, when `[m]_v! ≠ 0`. -/
theorem toralBinomial_smul_of_mem_weylLatticeWeight {mu : X} {w : IrreducibleIntegrable D v lam}
    (hw : w ∈ weylLatticeWeight D K lam mu) (y : Y) (c : ℤ) {m : ℕ}
    (hm : quantumFactorial v m ≠ 0) :
    toralBinomial D v v y c m • w = signedLaurentQuantumBinomial (D.pairing mu y + c) m • w := by
  rw [toralBinomial_smul_of_mem_weightSpace (mem_weylLatticeWeight.mp hw).2 y c hm, algebraMap_smul]

/-- A vector `w` of `V_A(λ)` has weight `ν` exactly when `K_y w = v^⟨ν, y⟩ w` in the `U_A`-module
`V_A(λ)`, for every `y`. -/
theorem coe_weylLattice_mem_weightSpace_iff {nu : X} {w : weylLattice D K lam} :
    (w : IrreducibleIntegrable D v lam) ∈ weightSpace D v (IrreducibleIntegrable D v lam) nu ↔
      ∀ y, (⟨k D v y, k_mem_integralForm y⟩ : integralForm D K) • w =
        (T (D.pairing nu y) : ℤ[T;T⁻¹]) • w := by
  refine mem_weightSpace.trans (forall_congr' fun y => ?_)
  rw [Subtype.ext_iff, Submodule.coe_smul, Submodule.coe_smul_of_tower, Subalgebra.smul_def,
    ← algebraMap_T_eq_laurentParameter_zpow, algebraMap_smul]

/-! ### Words in the divided powers and finite generation -/

/-- **`V_A(λ)_μ` is spanned by the vectors `F_(i₁)^(n₁) ⋯ F_(iₖ)^(nₖ) v_λ`** with `nⱼ > 0` and
`n₁ α_(i₁) + ⋯ + nₖ α_(iₖ) = λ - μ`, when `v` is not a root of unity. The words
`F_(i₁)^(n₁) ⋯ F_(iₖ)^(nₖ)` are those which lower weights by `λ - μ`. -/
theorem weylLatticeWeight_eq_span (hv : IsGenericQuantumParameter v) (mu : X) :
    weylLatticeWeight D K lam mu = Submodule.span ℤ[T;T⁻¹]
      ((fun l : List (ι × ℕ) => (l.map fun p =>
          quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2).prod •
            highestVector D v lam) ''
        {l | (∀ p ∈ l, 0 < p.2) ∧ (l.map fun p => p.2 • D.root p.1).sum = lam - mu}) := by
  -- Let `B μ` be the span on the right. It lies in `V(λ)_μ`, and the `B μ` add up to `V_A(λ)`.
  set word : List (ι × ℕ) → IrreducibleIntegrable D v lam := fun l =>
    (l.map fun p => quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2).prod •
      highestVector D v lam
  let B (mu : X) := Submodule.span ℤ[T;T⁻¹] (word ''
    {l | (∀ p ∈ l, 0 < p.2) ∧ (l.map fun p => p.2 • D.root p.1).sum = lam - mu})
  have hB (mu : X) : B mu ≤ weylLatticeWeight D K lam mu := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, ⟨-, hl⟩, rfl⟩
    refine ⟨mem_weylLattice_iff.mpr ⟨_, Subalgebra.list_prod_mem _ fun x hx => ?_, rfl⟩, ?_⟩
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      exact quantumDividedPower_f_mem_integralForm p.1 p.2
    · simpa [hl] using list_prod_quantumDividedPower_f_smul_mem_weightSpace
        (highestVector_mem_weightSpace (D := D) (q := v) (lam := lam))
        (fun i => v ^ D.symmetrizer i) l
  have hsup : ⨆ nu, B nu = (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] :=
    le_antisymm (iSup_le fun nu => (hB nu).trans inf_le_left)
      (weylLattice_le_of_forall_word fun l hl =>
        Submodule.mem_iSup_of_mem (lam - (l.map fun p => p.2 • D.root p.1).sum)
          (Submodule.subset_span ⟨l, ⟨hl, (sub_sub_cancel _ _).symm⟩, rfl⟩))
  have hind := (Submodule.iSupIndep_restrictScalars_iff ℤ[T;T⁻¹]).mpr
    (iSupIndep_weightSpace (D := D) (M := IrreducibleIntegrable D v lam) hv)
  have h := hind.iSup₂_inf_iSup_eq_iSup₂ (fun nu => (hB nu).trans inf_le_right) (· = mu)
  rwa [iSup_iSup_eq_left, iSup_iSup_eq_left, hsup, inf_comm] at h

/-- **Each `V_A(λ)_μ` is a finitely generated `ℤ[v, v⁻¹]`-module**, when `v` is not a root of
unity. -/
theorem fg_weylLatticeWeight (hv : IsGenericQuantumParameter v) (mu : X) :
    (weylLatticeWeight D K lam mu).FG := by
  rw [weylLatticeWeight_eq_span hv]
  exact Submodule.fg_def.mpr
    ⟨_, (D.linearIndependent_root.finite_setOf_sum_map_nsmul_eq _).image _, rfl⟩

/-- **`V_A(λ)` is finitely generated** over `A` when `V(λ)` is finite-dimensional and `v` is
not a root of unity. -/
theorem fg_weylLattice (hv : IsGenericQuantumParameter v)
    [FiniteDimensional K (IrreducibleIntegrable D v lam)] :
    ((weylLattice D K lam).restrictScalars ℤ[T;T⁻¹]).FG := by
  -- Only finitely many weight spaces of `V(λ)` are nonzero.
  have hS := Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace (D := D)
    (M := IrreducibleIntegrable D v lam) hv)
  have hS' : {mu | weylLatticeWeight D K lam mu ≠ ⊥}.Finite := hS.subset fun mu hmu h0 =>
    hmu (by rw [weylLatticeWeight_def, h0, Submodule.restrictScalars_bot, inf_bot_eq])
  have := hS'.to_subtype
  rw [← iSup_weylLatticeWeight, ← iSup_ne_bot_subtype]
  exact Submodule.fg_iSup _ fun mu => fg_weylLatticeWeight hv mu.val

/-- `V_A(λ)` is a finite `A`-module when `V(λ)` is finite-dimensional and `A → K` is injective. -/
instance [FaithfulSMul ℤ[T;T⁻¹] K]
    [FiniteDimensional K (IrreducibleIntegrable D (laurentParameter K) lam)] :
    Module.Finite ℤ[T;T⁻¹] (weylLattice D K lam) :=
  haveI := Module.Finite.iff_fg.mpr
    (fg_weylLattice (D := D) (lam := lam) (isGenericQuantumParameter_laurentParameter K))
  Module.Finite.equiv ((Submodule.restrictScalarsEquiv (S := ℤ[T;T⁻¹])
    (p := weylLattice D K lam)).restrictScalars ℤ[T;T⁻¹])

/-- **`V_A(λ)_λ = A v_λ`**, when `v` is not a root of unity: the only word with positive
exponents which lowers weights by `0` is the empty one. -/
theorem weylLatticeWeight_self (hv : IsGenericQuantumParameter v) :
    weylLatticeWeight D K lam lam = ℤ[T;T⁻¹] ∙ highestVector D v lam := by
  have h : {l : List (ι × ℕ) | (∀ p ∈ l, 0 < p.2) ∧
      (l.map fun p => p.2 • D.root p.1).sum = lam - lam} = {[]} := Set.ext fun l =>
    ⟨fun hl => (D.linearIndependent_root.sum_map_nsmul_eq_zero_iff hl.1).mp
      (by rw [hl.2, sub_self]),
      by rintro rfl; simp⟩
  rw [weylLatticeWeight_eq_span hv, h, Set.image_singleton]
  simp

/-! ### Words in Kashiwara's divided powers `fᵢ^(n)` -/

/-- On `v_λ`, the words in the `fᵢ^(n)` with indices in a set and the same words in the `Fᵢ^(n)`
have the same span over `ℤ[v, v⁻¹]`, since they agree up to powers of `v`. -/
private theorem span_image_normalizedF_word (s : Set (List (ι × ℕ))) :
    Submodule.span ℤ[T;T⁻¹] ((fun l : List (ι × ℕ) => (l.map fun p =>
        quantumDividedPower (v ^ D.symmetrizer p.1) (normalizedF D v p.1) p.2).prod •
          highestVector D v lam) '' s) =
      Submodule.span ℤ[T;T⁻¹] ((fun l : List (ι × ℕ) => (l.map fun p =>
        quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2).prod •
          highestVector D v lam) '' s) := by
  choose N hN using exists_list_prod_quantumDividedPower_normalizedF_smul
    (highestVector_mem_weightSpace (D := D) (q := v) (lam := lam))
  refine Eq.trans ?_ (Submodule.span_image_units_smul _ (fun l => (isUnit_T (N l)).unit) s)
  congr 2
  funext l
  rw [hN, ← algebraMap_T_eq_laurentParameter_zpow, algebraMap_smul, Units.smul_def,
    IsUnit.unit_spec]

/-- **`V_A(λ)_μ` is spanned by the vectors `f_(i₁)^(n₁) ⋯ f_(iₖ)^(nₖ) v_λ`** with `nⱼ > 0` and
`n₁ α_(i₁) + ⋯ + nₖ α_(iₖ) = λ - μ`, when `v` is not a root of unity. The words
`f_(i₁)^(n₁) ⋯ f_(iₖ)^(nₖ)` are those which lower weights by `λ - μ`. -/
theorem weylLatticeWeight_eq_span_normalizedF (hv : IsGenericQuantumParameter v) (mu : X) :
    weylLatticeWeight D K lam mu = Submodule.span ℤ[T;T⁻¹]
      ((fun l : List (ι × ℕ) => (l.map fun p =>
          quantumDividedPower (v ^ D.symmetrizer p.1) (normalizedF D v p.1) p.2).prod •
            highestVector D v lam) ''
        {l | (∀ p ∈ l, 0 < p.2) ∧ (l.map fun p => p.2 • D.root p.1).sum = lam - mu}) := by
  rw [weylLatticeWeight_eq_span hv, span_image_normalizedF_word]

variable (D K lam) in
/-- **`V_A(λ)` is spanned by the words in the `fᵢ^(n)` on `v_λ`** over `A = ℤ[v, v⁻¹]`, for
every `v`. -/
theorem restrictScalars_weylLattice_eq_span_normalizedF :
    (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] = Submodule.span ℤ[T;T⁻¹]
      (Set.range fun l : List (ι × ℕ) => (l.map fun p =>
        quantumDividedPower (v ^ D.symmetrizer p.1) (normalizedF D v p.1) p.2).prod •
          highestVector D v lam) := by
  rw [← Set.image_univ, span_image_normalizedF_word, Set.image_univ]
  exact restrictScalars_weylLattice_eq_span D K lam

/-- Let `g : V(λ) → V(μ)` be semilinear along `σ : K → K`, where `σ` preserves the image of
`A = ℤ[v, v⁻¹]`, and along `τ : U → U`. If `g` maps the highest vector into `V_A(μ)` and `τ` maps
the `fᵢ^(n)` into `U_A`, then `g` maps `V_A(λ)` into `V_A(μ)`. -/
theorem map_mem_weylLattice {mu : X} {σ : K →+* K}
    (hσ : ∀ a, σ (algebraMap ℤ[T;T⁻¹] K a) ∈ (algebraMap ℤ[T;T⁻¹] K).range)
    {τ : QuantizedEnvelopingAlgebra D v →+* QuantizedEnvelopingAlgebra D v}
    (g : IrreducibleIntegrable D v lam →ₛₗ[σ] IrreducibleIntegrable D v mu)
    (hτ : ∀ x w, g (x • w) = τ x • g w) (hu : g (highestVector D v lam) ∈ weylLattice D K mu)
    (hf : ∀ i n, τ (quantumDividedPower (v ^ D.symmetrizer i) (normalizedF D v i) n) ∈
      integralForm D K) {w : IrreducibleIntegrable D v lam} (hw : w ∈ weylLattice D K lam) :
    g w ∈ weylLattice D K mu := by
  rw [← Submodule.restrictScalars_mem ℤ[T;T⁻¹],
    restrictScalars_weylLattice_eq_span_normalizedF] at hw
  refine g.map_mem_of_mem_span (p := (weylLattice D K mu).restrictScalars ℤ[T;T⁻¹]) hσ ?_ hw
  rintro _ ⟨l, rfl⟩
  rw [hτ, map_list_prod, List.map_map, Submodule.restrictScalars_mem]
  refine smul_mem_weylLattice (list_prod_mem fun x hx => ?_) hu
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  exact hf p.1 p.2

/-! ### The weight grading -/

section Grading

variable [DecidableEq X]

variable (D lam) in
/-- **The weight grading** `V_A(λ) = ⊕_μ V_A(λ)_μ` of the Weyl lattice, as an internal grading of
the `ℤ[v, v⁻¹]`-module `V_A(λ)`, when `v` is not a root of unity. -/
noncomputable def weylLatticeGrading (hv : IsGenericQuantumParameter v) :
    InternalGrading ℤ[T;T⁻¹] (weylLattice D K lam) X :=
  InternalGrading.map
    ⟨fun mu => (weylLatticeWeight D K lam mu).comap
        ((weylLattice D K lam).restrictScalars ℤ[T;T⁻¹]).subtype,
      DirectSum.isInternal_submodule_comap_subtype
        (iSupIndep_weylLatticeWeight hv)
        iSup_weylLatticeWeight⟩
    ((Submodule.restrictScalarsEquiv (S := ℤ[T;T⁻¹]) (p := weylLattice D K lam)).restrictScalars
      ℤ[T;T⁻¹])

/-- The degree-`μ` piece of `V_A(λ)` consists of its vectors of weight `μ`. -/
@[simp]
theorem mem_weylLatticeGrading_piece (hv : IsGenericQuantumParameter v) {mu : X}
    {w : weylLattice D K lam} :
    w ∈ (weylLatticeGrading D lam hv).piece mu ↔
      (w : IrreducibleIntegrable D v lam) ∈ weightSpace D v (IrreducibleIntegrable D v lam) mu := by
  rw [weylLatticeGrading, InternalGrading.mem_map_piece_iff, Submodule.mem_comap,
    mem_weylLatticeWeight]
  simp only [LinearEquiv.restrictScalars_symm_apply, Submodule.restrictScalarsEquiv_symm_apply,
    Submodule.coe_subtype]
  exact and_iff_right w.property

/-- `v_λ` lies in the degree-`λ` piece of `V_A(λ)`. -/
theorem weylLatticeHighestVector_mem_weylLatticeGrading_piece (hv : IsGenericQuantumParameter v) :
    weylLatticeHighestVector D K lam ∈ (weylLatticeGrading D lam hv).piece lam :=
  (mem_weylLatticeGrading_piece hv).mpr <| by
    rw [coe_weylLatticeHighestVector]
    exact highestVector_mem_weightSpace

/-- The degree-`λ` piece of `V_A(λ)` is `A v_λ`. -/
theorem weylLatticeGrading_piece_self (hv : IsGenericQuantumParameter v) :
    (weylLatticeGrading D lam hv).piece lam =
      ℤ[T;T⁻¹] ∙ weylLatticeHighestVector D K lam := by
  ext w
  rw [mem_weylLatticeGrading_piece, Submodule.mem_span_singleton]
  have h := congrArg (w.val ∈ ·) (weylLatticeWeight_self (D := D) (lam := lam) hv)
  simp only [mem_weylLatticeWeight, w.property, true_and, eq_iff_iff,
    Submodule.mem_span_singleton] at h
  simp only [h, Subtype.ext_iff, Submodule.coe_smul_of_tower, coe_weylLatticeHighestVector]

/-! The generators of `U_A` on the weight pieces. -/

variable {mu : X} {w : weylLattice D K lam}

/-- `K_y` acts on `V_A(λ)_μ` by `v^⟨μ, y⟩`. -/
theorem k_smul_of_mem_weylLatticeGrading_piece {hv : IsGenericQuantumParameter v}
    (hw : w ∈ (weylLatticeGrading D lam hv).piece mu) (y : Y) :
    (⟨k D v y, k_mem_integralForm y⟩ : integralForm D K) • w =
      (T (D.pairing mu y) : ℤ[T;T⁻¹]) • w :=
  coe_weylLattice_mem_weightSpace_iff.mp ((mem_weylLatticeGrading_piece hv).mp hw) y

/-- `[K_y; c choose n]` acts on `V_A(λ)_μ` by `[⟨μ, y⟩ + c choose n]_v`. -/
theorem toralBinomial_smul_of_mem_weylLatticeGrading_piece {hv : IsGenericQuantumParameter v}
    (hw : w ∈ (weylLatticeGrading D lam hv).piece mu) (y : Y) (c : ℤ) (n : ℕ) :
    (⟨_, toralBinomial_mem_integralForm (D := D) (K := K) y c n⟩ : integralForm D K) • w =
      signedLaurentQuantumBinomial (D.pairing mu y + c) n • w :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, Subalgebra.smul_def, Submodule.coe_smul_of_tower]
    exact toralBinomial_smul_of_mem_weylLatticeWeight
      (mem_weylLatticeWeight.mpr ⟨w.property, (mem_weylLatticeGrading_piece hv).mp hw⟩) y c
      (quantumFactorial_ne_zero hv n)

/-- `[Kᵢ; 0 choose n]` acts on `V_A(λ)_μ` by `[⟨μ, hᵢ⟩ choose n]_(vᵢ)`, `vᵢ = v^(dᵢ)`. -/
theorem simpleToralBinomial_smul_of_mem_weylLatticeGrading_piece {hv : IsGenericQuantumParameter v}
    (hw : w ∈ (weylLatticeGrading D lam hv).piece mu) (i : ι) (n : ℕ) :
    (⟨_, simpleToralBinomial_mem_integralForm (D := D) (K := K) i n⟩ : integralForm D K) • w =
      AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (D.symmetrizer i : ℤ))
        (signedLaurentQuantumBinomial (D.pairing mu (D.coroot i)) n) • w :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, Subalgebra.smul_def, Submodule.coe_smul_of_tower,
      simpleToralBinomial_smul_of_mem_weightSpace ((mem_weylLatticeGrading_piece hv).mp hw) i
        (quantumFactorial_ne_zero (hv.pow (D.symmetrizer_pos i)) n), algebraMap_smul]

/-- `Eᵢ^(r)` maps `V_A(λ)_μ` into `V_A(λ)_(μ + r αᵢ)`. -/
theorem quantumDividedPower_e_smul_mem_weylLatticeGrading_piece {hv : IsGenericQuantumParameter v}
    (hw : w ∈ (weylLatticeGrading D lam hv).piece mu) (i : ι) (r : ℕ) :
    (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i r⟩ : integralForm D K) • w ∈
      (weylLatticeGrading D lam hv).piece (mu + r • D.root i) := by
  rw [mem_weylLatticeGrading_piece, Submodule.coe_smul, Subalgebra.smul_def]
  exact quantumDividedPower_e_smul_mem_weightSpace ((mem_weylLatticeGrading_piece hv).mp hw) i r _

/-- `Fᵢ^(r)` maps `V_A(λ)_μ` into `V_A(λ)_(μ - r αᵢ)`. -/
theorem quantumDividedPower_f_smul_mem_weylLatticeGrading_piece {hv : IsGenericQuantumParameter v}
    (hw : w ∈ (weylLatticeGrading D lam hv).piece mu) (i : ι) (r : ℕ) :
    (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i r⟩ : integralForm D K) • w ∈
      (weylLatticeGrading D lam hv).piece (mu - r • D.root i) := by
  rw [mem_weylLatticeGrading_piece, Submodule.coe_smul, Subalgebra.smul_def]
  exact quantumDividedPower_f_smul_mem_weightSpace ((mem_weylLatticeGrading_piece hv).mp hw) i r _

end Grading

/-! ### Torsion-freeness -/

/-- `V(λ)`, and so every `V_A(λ)_μ`, is torsion-free over `ℤ[v, v⁻¹]` when `ℤ[v, v⁻¹] → K` is
injective. -/
instance [FaithfulSMul ℤ[T;T⁻¹] K] :
    Module.IsTorsionFree ℤ[T;T⁻¹] (IrreducibleIntegrable D v lam) :=
  Module.IsTorsionFree.trans (R := K)

/-! ### The highest weight piece -/

section HighestPiece

variable [FaithfulSMul ℤ[T;T⁻¹] K] [DecidableEq X]

/-- The weight grading of `V_A(λ)`; `v` is not a root of unity, as `A → K` is injective. -/
local notation "𝒢" => weylLatticeGrading D lam (isGenericQuantumParameter_laurentParameter K)

variable (D K) in
/-- **`V_A(λ)_λ` is free of rank one** over `A`: `A ≃ V_A(λ)_λ`, `a ↦ a v_λ`, for `λ` dominant, when
`A → K` is injective. -/
noncomputable def weylLatticeHighestPieceEquiv (hlam : D.IsDominant lam) :
    ℤ[T;T⁻¹] ≃ₗ[ℤ[T;T⁻¹]] (𝒢).piece lam :=
  (LinearEquiv.toSpanNonzeroSingleton ℤ[T;T⁻¹] _ (weylLatticeHighestVector D K lam) fun h =>
    highestVector_ne_zero (laurentParameter_ne_zero K) hlam <| by
      rw [← coe_weylLatticeHighestVector, h, ZeroMemClass.coe_zero]).trans
    (LinearEquiv.ofEq _ _ (weylLatticeGrading_piece_self _).symm)

@[simp]
theorem coe_weylLatticeHighestPieceEquiv_apply (hlam : D.IsDominant lam) (a : ℤ[T;T⁻¹]) :
    (weylLatticeHighestPieceEquiv D K hlam a : weylLattice D K lam) =
      a • weylLatticeHighestVector D K lam := by
  rw [weylLatticeHighestPieceEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.toSpanNonzeroSingleton_apply]

variable (D K) in
/-- The coordinate of `v_λ` in the weight-`λ` component, an `A`-linear functional on `V_A(λ)`, for
`λ` dominant, when `A → K` is injective. -/
noncomputable def weylLatticeHighestCoordinate (hlam : D.IsDominant lam) :
    weylLattice D K lam →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  (weylLatticeHighestPieceEquiv D K hlam).symm.toLinearMap ∘ₗ homogeneousProj (𝒢).piece lam

@[simp]
theorem weylLatticeHighestCoordinate_weylLatticeHighestVector (hlam : D.IsDominant lam) :
    weylLatticeHighestCoordinate D K hlam (weylLatticeHighestVector D K lam) = 1 := by
  rw [weylLatticeHighestCoordinate, LinearMap.comp_apply,
    homogeneousProj_apply_of_mem _ (weylLatticeHighestVector_mem_weylLatticeGrading_piece _),
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq]
  exact Subtype.ext (by rw [coe_weylLatticeHighestPieceEquiv_apply, one_smul])

/-- The component of `w ∈ V_A(λ)` of weight `λ` is `weylLatticeHighestCoordinate D K hlam w • v_λ`.
As `A v_λ` is free on `v_λ`, this determines the functional. -/
theorem weylLatticeHighestCoordinate_smul_weylLatticeHighestVector (hlam : D.IsDominant lam)
    (w : weylLattice D K lam) :
    weylLatticeHighestCoordinate D K hlam w • weylLatticeHighestVector D K lam =
      (homogeneousProj (𝒢).piece lam w : weylLattice D K lam) := by
  rw [← coe_weylLatticeHighestPieceEquiv_apply hlam, weylLatticeHighestCoordinate,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

/-- `weylLatticeHighestCoordinate` vanishes on `V_A(λ)_μ` for `μ ≠ λ`. -/
theorem weylLatticeHighestCoordinate_eq_zero_of_mem_weylLatticeGrading_piece
    (hlam : D.IsDominant lam) {mu : X} (hmu : mu ≠ lam) {w : weylLattice D K lam}
    (hw : w ∈ (𝒢).piece mu) : weylLatticeHighestCoordinate D K hlam w = 0 := by
  rw [weylLatticeHighestCoordinate, LinearMap.comp_apply, homogeneousProj_apply_of_mem_ne _ hw hmu,
    map_zero]

end HighestPiece

/-! ### Base change to `K` -/

/-- When `vᵢ ≠ vᵢ⁻¹` for every `i`, `V_A(λ)` spans `V(λ)` over `K`. -/
theorem span_weylLattice_eq_top
    (hv : ∀ i, v ^ D.symmetrizer i - (v ^ D.symmetrizer i)⁻¹ ≠ 0) :
    Submodule.span K (weylLattice D K lam : Set (IrreducibleIntegrable D v lam)) = ⊤ := by
  refine eq_top_iff.mpr (span_list_prod_f_smul_highestVector_eq_top.symm.le.trans
    (Submodule.span_mono ?_))
  rintro _ ⟨l, rfl⟩
  refine mem_weylLattice_iff.mpr ⟨_, ?_, rfl⟩
  exact Subalgebra.list_prod_mem _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact f_mem_integralForm (hv i)

section FractionField

variable [IsFractionRing ℤ[T;T⁻¹] K]

variable (D K lam) in
/-- Over the field of fractions `K` of `ℤ[v, v⁻¹]`, the inclusion `V_A(λ) → V(λ)` exhibits `V(λ)`
as the base change of `V_A(λ)` to `K`. -/
theorem isBaseChange_weylLattice :
    IsBaseChange K ((weylLattice D K lam).restrictScalars ℤ[T;T⁻¹]).subtype :=
  Submodule.isBaseChange_subtype_of_span_eq_top _ (nonZeroDivisors ℤ[T;T⁻¹])
    (span_weylLattice_eq_top fun i =>
      ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)).sub_inv_ne_zero)

variable (D K lam) in
/-- **`K ⊗_A V_A(λ) ≅ V(λ)`**, `c ⊗ w ↦ c • w`, over the field of fractions `K` of
`A = ℤ[v, v⁻¹]`. -/
noncomputable def weylLatticeBaseChangeEquiv :
    K ⊗[ℤ[T;T⁻¹]] ↥((weylLattice D K lam).restrictScalars ℤ[T;T⁻¹]) ≃ₗ[K]
      IrreducibleIntegrable D v lam :=
  (isBaseChange_weylLattice D K lam).equiv

@[simp]
theorem weylLatticeBaseChangeEquiv_tmul (c : K)
    (w : (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹]) :
    weylLatticeBaseChangeEquiv D K lam (c ⊗ₜ w) = c • (w : IrreducibleIntegrable D v lam) :=
  IsBaseChange.equiv_tmul _ c w

end FractionField

/-! ### The checks: weights orthogonal to the simple coroots, and rank one -/

section Orthogonal

variable (D K) in
/-- **Check (weights orthogonal to the simple coroots)**: when `⟨λ, hᵢ⟩ = 0` for every `i`,
`V_A(λ) = A v_λ`, for every parameter `v`. For a datum without simple roots this is every
`λ ∈ X`. -/
theorem weylLattice_eq_span_of_coweight_eq_zero (h : ∀ i, D.coweight lam i = 0) :
    (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] = ℤ[T;T⁻¹] ∙ highestVector D v lam := by
  refine le_antisymm (fun w hw => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    highestVector_mem_weylLattice)
  obtain ⟨x, hx, rfl⟩ := mem_weylLattice_iff.mp hw
  refine smul_mem_of_mem_integralForm _ (integralFormGenerators_subset_smul_mem_span ?_ ?_ ?_) hx
    (Submodule.mem_span_singleton_self _)
  · rintro _ rfl
    exact ⟨lam, highestVector_mem_weightSpace⟩
  · rintro i (_ | n) _ rfl
    · simp
    rw [quantumDividedPower_e_succ_smul_eq_zero (e_smul_highestVector i)]
    exact zero_mem _
  · rintro i (_ | n) _ rfl
    · simp
    rw [quantumDividedPower_smul_eq_zero_of_le
      (f_pow_succ_smul_highestVector_eq_zero (n := 0) (h i)) (Nat.le_add_left 1 n)]
    exact zero_mem _

variable (D K) in
/-- **Check (weights orthogonal to the simple coroots)**: when `⟨λ, hᵢ⟩ = 0` for every `i` and
`A → K` is injective, the map `a ↦ a v_λ` is an isomorphism `A ≃ V_A(λ)` of modules over
`A = ℤ[v, v⁻¹]`. -/
noncomputable def weylLatticeEquivOfCoweightEqZero [FaithfulSMul ℤ[T;T⁻¹] K]
    (h : ∀ i, D.coweight lam i = 0) :
    ℤ[T;T⁻¹] ≃ₗ[ℤ[T;T⁻¹]] (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] :=
  (LinearEquiv.toSpanNonzeroSingleton ℤ[T;T⁻¹] _ (highestVector D v lam)
    (highestVector_ne_zero (isGenericQuantumParameter_laurentParameter K).ne_zero
      (D.isDominant_iff.mpr fun i => (h i).ge))).trans
    (LinearEquiv.ofEq _ _ (weylLattice_eq_span_of_coweight_eq_zero D K h).symm)

variable (D K) in
@[simp]
theorem coe_weylLatticeEquivOfCoweightEqZero_apply [FaithfulSMul ℤ[T;T⁻¹] K]
    (h : ∀ i, D.coweight lam i = 0) (a : ℤ[T;T⁻¹]) :
    (weylLatticeEquivOfCoweightEqZero D K h a : IrreducibleIntegrable D v lam) =
      a • highestVector D v lam := by
  rw [weylLatticeEquivOfCoweightEqZero, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.toSpanNonzeroSingleton_apply]

/-- **Check (weights orthogonal to the simple coroots)**: when `v` is not a root of unity and
`⟨μ, hᵢ⟩ = 0` for every `i`, a nonzero `U_A`-linear map `V_A(λ) → V_A(μ)` exists only for `λ = μ`.
So, for such `v`, the `U_A`-module `V_A(μ)` determines `μ`. -/
theorem eq_of_linearMap_weylLattice_ne_zero_of_coweight_eq_zero (hv : IsGenericQuantumParameter v)
    {mu : X} (hmu : ∀ i, D.coweight mu i = 0)
    {φ : weylLattice D K lam →ₗ[integralForm D K] weylLattice D K mu} (hφ : φ ≠ 0) : lam = mu := by
  set x := weylLatticeHighestVector D K lam with hx_def
  have hx : φ x ≠ 0 := fun h => hφ <|
    LinearMap.ext_on span_weylLatticeHighestVector (by simpa [Set.eqOn_singleton] using h)
  have hxlam : (x : IrreducibleIntegrable D v lam) ∈ weightSpace D v _ lam := by
    rw [hx_def, coe_weylLatticeHighestVector]
    exact highestVector_mem_weightSpace
  -- The image of `v_λ` has weight `λ`, and every vector of `V_A(μ) = A v_μ` has weight `μ`.
  have hlam : (φ x : IrreducibleIntegrable D v mu) ∈ weightSpace D v _ lam :=
    coe_weylLattice_mem_weightSpace_iff.mpr fun y => by
      rw [← map_smul, coe_weylLattice_mem_weightSpace_iff.mp hxlam y,
        LinearMap.map_smul_of_tower]
  have hmu' : (φ x : IrreducibleIntegrable D v mu) ∈ weightSpace D v _ mu := by
    have h : (φ x : IrreducibleIntegrable D v mu) ∈
        (weylLattice D K mu).restrictScalars ℤ[T;T⁻¹] := (φ x).property
    rw [weylLattice_eq_span_of_coweight_eq_zero D K hmu, Submodule.mem_span_singleton] at h
    obtain ⟨a, ha⟩ := h
    rw [← ha, ← algebraMap_smul K a]
    exact Submodule.smul_mem _ _ highestVector_mem_weightSpace
  by_contra hne
  exact hx (Subtype.ext (Submodule.disjoint_def.mp ((iSupIndep_weightSpace hv).pairwiseDisjoint hne)
    _ hlam hmu'))

/-- **Check (torus)**: for a datum without simple roots, `V_A(λ) = A v_λ` for every `λ ∈ X`. -/
example [IsEmpty ι] (lam : X) :
    (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] = ℤ[T;T⁻¹] ∙ highestVector D v lam :=
  weylLattice_eq_span_of_coweight_eq_zero D K isEmptyElim

/-- **Check (torus)**: for a datum without simple roots and `v` not a root of unity, the
`U_A`-module `V_A(λ)` determines `λ`. -/
example [IsEmpty ι] (hv : IsGenericQuantumParameter v) {lam mu : X}
    (φ : weylLattice D K lam →ₗ[integralForm D K] weylLattice D K mu) (hφ : φ ≠ 0) : lam = mu :=
  eq_of_linearMap_weylLattice_ne_zero_of_coweight_eq_zero hv isEmptyElim hφ

end Orthogonal

section Zero

/-- **Check `λ = 0`**: `V_A(0) = A v_0`. -/
theorem weylLattice_zero :
    (weylLattice D K (0 : X)).restrictScalars ℤ[T;T⁻¹] =
      ℤ[T;T⁻¹] ∙ highestVector D (laurentParameter K) (0 : X) :=
  weylLattice_eq_span_of_coweight_eq_zero D K D.coweight_zero

/-- `U_A` acts on `V_A(0)` by the counit `U_A → A`, which is defined when `A → K` is injective. -/
theorem smul_eq_integralFormCounit_smul_of_mem_weylLattice_zero [FaithfulSMul ℤ[T;T⁻¹] K]
    (x : integralForm D K) {w : IrreducibleIntegrable D (laurentParameter K) (0 : X)}
    (hw : w ∈ weylLattice D K 0) : x • w = integralFormCounit D K x • w := by
  obtain ⟨y, -, rfl⟩ := mem_weylLattice_iff.mp hw
  rw [Subalgebra.smul_def, ← mul_smul, smul_highestVector_zero_eq_counitAlgHom_smul,
    smul_highestVector_zero_eq_counitAlgHom_smul, map_mul, mul_smul,
    ← algebraMap_integralFormCounit (D := D) (K := K) x, algebraMap_smul]

end Zero

/-- For `λ` dominant with `⟨λ, hᵢ⟩ = n`, the divided powers `Fᵢ^(j) v_λ`, `0 ≤ j ≤ n`, are linearly
independent over `ℤ[v, v⁻¹]`, when `ℤ[v, v⁻¹] → K` is injective. -/
theorem linearIndependent_quantumDividedPower_f_smul_highestVector [FaithfulSMul ℤ[T;T⁻¹] K]
    (hlam : D.IsDominant lam) {i : ι} {n : ℕ} (hn : D.coweight lam i = n) :
    LinearIndependent ℤ[T;T⁻¹] fun j : Fin (n + 1) =>
      quantumDividedPower (v ^ D.symmetrizer i) (f D v i) j • highestVector D v lam :=
  LinearIndependent.restrict_scalars' (K := K) _
    (linearIndependent_quantumDividedPower_f_smul_highestVector_of_isGenericQuantumParameter
      (isGenericQuantumParameter_laurentParameter K) hlam hn.ge)

section RankOne

variable [Subsingleton ι]

/-- In rank one, when `v` is not a root of unity, every word in the divided powers of `Fᵢ` is a
Laurent multiple of a single divided power. -/
private theorem exists_list_prod_eq_smul (hv : IsGenericQuantumParameter v) (i : ι)
    (l : List (ι × ℕ)) : ∃ (b : ℤ[T;T⁻¹]) (N : ℕ),
      (l.map fun p => quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2).prod =
        b • quantumDividedPower (v ^ D.symmetrizer i) (f D v i) N := by
  induction l with
  | nil => exact ⟨1, 0, by simp⟩
  | cons p l ih =>
    obtain ⟨b, N, h⟩ := ih
    refine ⟨b * AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (D.symmetrizer i : ℤ))
      (laurentQuantumBinomial (p.2 + N) p.2), p.2 + N, ?_⟩
    rw [List.map_cons, List.prod_cons, h, Subsingleton.elim p.1 i, mul_smul_comm,
      quantumDividedPower_mul_quantumDividedPower _
        (quantumFactorial_ne_zero (hv.pow (D.symmetrizer_pos i)) _), mul_smul]
    congr 1
    rw [← algebraMap_smul K (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ _ _),
      algebraMap_eq_laurentEval_laurentParameter,
      laurentEval_mapDomainAlgHom_mulRight_laurentQuantumBinomial, val_laurentParameterUnit,
      zpow_natCast]

/-- **Check (rank one)**: for a datum with one simple root `i` and `⟨λ, hᵢ⟩ = n ≥ 0`, the lattice
`V_A(λ)` is the `ℤ[v, v⁻¹]`-span of the divided powers `Fᵢ^(j) v_λ`, `0 ≤ j ≤ n`, when `v` is not
a root of unity. -/
theorem weylLattice_eq_span_of_subsingleton (hv : IsGenericQuantumParameter v) (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) :
    (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] = Submodule.span ℤ[T;T⁻¹]
      (Set.range fun j : Fin (n + 1) =>
        quantumDividedPower (v ^ D.symmetrizer i) (f D v i) j • highestVector D v lam) := by
  refine le_antisymm (weylLattice_le_of_forall_word fun l _ => ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨b, N, h⟩ := exists_list_prod_eq_smul (D := D) hv i l
    rw [h, smul_assoc]
    refine Submodule.smul_mem _ b ?_
    rcases lt_or_ge N (n + 1) with hN | hN
    · exact Submodule.subset_span ⟨⟨N, hN⟩, rfl⟩
    · rw [quantumDividedPower_smul_eq_zero_of_le (f_pow_succ_smul_highestVector_eq_zero hn) hN]
      exact zero_mem _
  · rintro _ ⟨j, rfl⟩
    exact mem_weylLattice_iff.mpr ⟨_, quantumDividedPower_f_mem_integralForm i j, rfl⟩

variable [FaithfulSMul ℤ[T;T⁻¹] K]

/-- **Check (rank one)**: for a datum with one simple root `i` and `⟨λ, hᵢ⟩ = n ≥ 0`, `V_A(λ)` is
free over `ℤ[v, v⁻¹]` with basis `Fᵢ^(j) v_λ`, `0 ≤ j ≤ n`, whatever the lattices `X`, `Y`, when
`ℤ[v, v⁻¹] → K` is injective.
For `A₁` with `n = 2` this is `b₀, b₁ = F b₀, b₂ = F^(2) b₀`, and
`e_smul_quantumDividedPower_f_succ_smul_highestVector` gives `E b₁ = [2]_(vᵢ) b₀`. -/
noncomputable def weylLatticeBasisOfSubsingleton (i : ι) {n : ℕ} (hn : D.coweight lam i = n) :
    Basis (Fin (n + 1)) ℤ[T;T⁻¹] ((weylLattice D K lam).restrictScalars ℤ[T;T⁻¹]) :=
  (Basis.span (linearIndependent_quantumDividedPower_f_smul_highestVector
    (D.isDominant_iff.mpr fun k => by
      rw [Subsingleton.elim k i, hn]; exact Int.natCast_nonneg n) hn)).map
    (LinearEquiv.ofEq _ _ (weylLattice_eq_span_of_subsingleton
      (isGenericQuantumParameter_laurentParameter K) i hn).symm)

@[simp]
theorem coe_weylLatticeBasisOfSubsingleton_apply (i : ι) {n : ℕ} (hn : D.coweight lam i = n)
    (j : Fin (n + 1)) :
    (weylLatticeBasisOfSubsingleton (K := K) i hn j : IrreducibleIntegrable D v lam) =
      quantumDividedPower (v ^ D.symmetrizer i) (f D v i) j • highestVector D v lam := by
  simp [weylLatticeBasisOfSubsingleton, Basis.span_apply]

/-- The basis `weylLatticeBasisOfSubsingleton`, as a basis of the `U_A`-module `V_A(λ)` with its
structure of `ℤ[v, v⁻¹]`-module, instead of the `ℤ[v, v⁻¹]`-submodule of `V(λ)`. -/
noncomputable def weylLatticeModuleBasisOfSubsingleton (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) : Basis (Fin (n + 1)) ℤ[T;T⁻¹] (weylLattice D K lam) :=
  (weylLatticeBasisOfSubsingleton i hn).map
    ((Submodule.restrictScalarsEquiv ℤ[T;T⁻¹] _ _ (weylLattice D K lam)).restrictScalars ℤ[T;T⁻¹])

@[simp]
theorem coe_weylLatticeModuleBasisOfSubsingleton_apply (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) (j : Fin (n + 1)) :
    (weylLatticeModuleBasisOfSubsingleton (K := K) i hn j : IrreducibleIntegrable D v lam) =
      quantumDividedPower (v ^ D.symmetrizer i) (f D v i) j • highestVector D v lam := by
  rw [weylLatticeModuleBasisOfSubsingleton, Basis.map_apply, LinearEquiv.restrictScalars_apply]
  -- `Submodule.restrictScalarsEquiv` does not change the underlying vector.
  exact coe_weylLatticeBasisOfSubsingleton_apply i hn j

end RankOne

/-! ### Checks on `A₁` -/

section A₁

variable [FaithfulSMul ℤ[T;T⁻¹] K]

/-- Simply connected `A₁`, with `X = ℤω`: `V_A(nω)` is free over
`ℤ[v, v⁻¹]` on the divided powers `F^(j) v_(nω)`, `0 ≤ j ≤ n`, when `ℤ[v, v⁻¹] → K` is
injective. -/
example (n : ℕ) :
    let D₁ := CartanDatum.rankOne (2 • LinearMap.id : Module.Dual ℤ ℤ) 1 (by simp)
    ∃ b : Basis (Fin (n + 1)) ℤ[T;T⁻¹]
        ((weylLattice D₁ K (n • LinearMap.id)).restrictScalars ℤ[T;T⁻¹]),
      ∀ j, (b j : IrreducibleIntegrable D₁ v (n • LinearMap.id)) =
        quantumDividedPower v (f D₁ v ()) j • highestVector D₁ v (n • LinearMap.id) := by
  intro D₁
  have hn : D₁.coweight (n • LinearMap.id) () = n := by simp [D₁, CartanDatum.coweight_def]
  exact ⟨weylLatticeBasisOfSubsingleton () hn, fun j => by simp [D₁]⟩

/-- `A₁` with a central direction, `X = ℤω ⊕ ℤ` (`Y = ℤ²`, `h = e₁`, `α = 2e₁*`): `V_A(nω)` is
again free on the `F^(j) v_(nω)`, `0 ≤ j ≤ n`, when `ℤ[v, v⁻¹] → K` is injective. -/
example (n : ℕ) :
    let D₂ := CartanDatum.rankOne
      (2 • LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 0 : Module.Dual ℤ (Fin 2 → ℤ))
      (Pi.single 0 1) (by simp)
    let ω : Module.Dual ℤ (Fin 2 → ℤ) := LinearMap.proj 0
    ∃ b : Basis (Fin (n + 1)) ℤ[T;T⁻¹] ((weylLattice D₂ K (n • ω)).restrictScalars ℤ[T;T⁻¹]),
      ∀ j, (b j : IrreducibleIntegrable D₂ v (n • ω)) =
        quantumDividedPower v (f D₂ v ()) j • highestVector D₂ v (n • ω) := by
  intro D₂ ω
  have hn : D₂.coweight (n • ω) () = n := by simp [D₂, ω, CartanDatum.coweight_def]
  exact ⟨weylLatticeBasisOfSubsingleton () hn, fun j => by simp [D₂]⟩

/-- `A₁` with a central direction, `X = ℤω ⊕ ℤ`: for the central character `λ = e₂*`,
`V_A(λ) = A v_λ`. -/
example :
    let D₂ := CartanDatum.rankOne
      (2 • LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 0 : Module.Dual ℤ (Fin 2 → ℤ))
      (Pi.single 0 1) (by simp)
    let c : Module.Dual ℤ (Fin 2 → ℤ) := LinearMap.proj 1
    (weylLattice D₂ K c).restrictScalars ℤ[T;T⁻¹] = ℤ[T;T⁻¹] ∙ highestVector D₂ v c := by
  intro D₂ c
  exact weylLattice_eq_span_of_coweight_eq_zero D₂ K fun _ => by
    simp [D₂, c, CartanDatum.coweight_def]

/-- `A₁`, `λ = ω`: `E (F v_ω) = v_ω`. -/
example :
    let D₁ := CartanDatum.rankOne (2 • LinearMap.id : Module.Dual ℤ ℤ) 1 (by simp)
    e D₁ v () • quantumDividedPower v (f D₁ v ()) 1 • highestVector D₁ v LinearMap.id =
      highestVector D₁ v LinearMap.id := by
  intro D₁
  have hv := isGenericQuantumParameter_laurentParameter K
  have h := e_smul_quantumDividedPower_f_succ_smul_highestVector (D := D₁) (lam := LinearMap.id)
    () (j := 0) (quantumInteger_ne_zero (hv.pow (D₁.symmetrizer_pos ())) (by omega))
  have hc : D₁.coweight LinearMap.id () = 1 := by simp [D₁, CartanDatum.coweight_def]
  have hs : D₁.symmetrizer () = 1 := CartanDatum.rankOne_symmetrizer _ _ _ _
  simpa [hc, hs, quantumInteger_one hv.sub_inv_ne_zero] using h

/-- `A₁`, `λ = 2ω`: on `b₀ = v_(2ω)`, `b₁ = F^(1) b₀`, `b₂ = F^(2) b₀`, `E b₁ = [2]_v b₀` and
`E b₂ = b₁`. -/
example :
    let D₁ := CartanDatum.rankOne (2 • LinearMap.id : Module.Dual ℤ ℤ) 1 (by simp)
    let b : ℕ → IrreducibleIntegrable D₁ v (2 • LinearMap.id) := fun j =>
      quantumDividedPower v (f D₁ v ()) j • highestVector D₁ v (2 • LinearMap.id)
    e D₁ v () • b 1 = quantumInteger v 2 • b 0 ∧ e D₁ v () • b 2 = b 1 := by
  intro D₁ b
  have hv := isGenericQuantumParameter_laurentParameter K
  have h (j : ℕ) := e_smul_quantumDividedPower_f_succ_smul_highestVector (D := D₁)
    (lam := 2 • LinearMap.id) () (j := j)
    (quantumInteger_ne_zero (hv.pow (D₁.symmetrizer_pos ())) (by omega))
  have hc : D₁.coweight (2 • LinearMap.id) () = 2 := by simp [D₁, CartanDatum.coweight_def]
  have hs : D₁.symmetrizer () = 1 := CartanDatum.rankOne_symmetrizer _ _ _ _
  simp only [hc, hs, pow_one] at h
  exact ⟨by simpa [b] using h 0, by simpa [b, quantumInteger_one hv.sub_inv_ne_zero] using h 1⟩

end A₁

end TauCeti.QuantizedEnvelopingAlgebra
