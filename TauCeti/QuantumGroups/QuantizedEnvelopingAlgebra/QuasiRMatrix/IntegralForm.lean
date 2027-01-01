/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.Over
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.QuasiRMatrix.Action
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.TensorProduct.Lattice
import TauCeti.QuantumGroups.QuantumInteger.Semilinear

/-!
# The quasi-R-matrix preserves integral forms

Let `U = QuantizedEnvelopingAlgebra D q` over a field `K`, and let `A` be a commutative ring with a
map to `K` whose image contains all integer powers of the `qᵢ`. Let `M` and `N` be `U`-modules for
which Lusztig's quasi-R-matrix `Θ^L` and its inverse `Θ` act on `M ⊗ N`. This file shows that `Θ^L`
and `Θ` preserve the `A`-lattice `L ⊗ P` in `M ⊗ N`, the `A`-span of the `m ⊗ n` with `m ∈ L` and
`n ∈ P`, when

* `L ⊆ M` is an `A`-submodule stable under the divided powers `Fᵢ^(r)`, and
* `P ⊆ N` is the `A`-span of the words in the `Fᵢ^(r)` on a weight vector `n₀` with `Eᵢ n₀ = 0` for
  all `i`.

For example, `L` is the `A`-span of the basis of a based module, and `P` is the lattice `V_R(λ)` in
the highest-weight module `V(λ)`, for a ring `A = R` between `ℤ[v, v⁻¹]` and `K`. The dual statement
is for `P ⊗ L` with words in the `Eᵢ^(r)` on a weight vector killed by all `Fᵢ`, and for the
Chevalley twist of `V_R(λ)`.

The proof is that `L ⊗ P` is generated over the divided powers of the coproducts `Δ(Fᵢ)` by the
vectors `m ⊗ n₀` with `m ∈ L`. The same holds for `Δ'(Fᵢ) = Fᵢ ⊗ Kᵢ + 1 ⊗ Fᵢ`. Both are proved in
`TauCeti/QuantumGroups/QuantizedEnvelopingAlgebra/Module/TensorProduct/Lattice.lean`. Now `Θ^L`
fixes the vectors `m ⊗ n₀`, and `Δ(Fᵢ) Θ^L = Θ^L Δ'(Fᵢ)`. So `Θ^L` maps `L ⊗ P` onto itself. The
proof does not use integrality of the components `Θ^L_ν`, or bar involutions on `M` and `N`. Also
`q` may be a root of unity as long as `qᵢ² ≠ 1`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.quasiROperator_mem_map₂_mk_wordLattice_f_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiROperator_mem_map₂_mk_wordLattice_e_iff`: `Θ` preserves
  these lattices.
* `TauCeti.QuantizedEnvelopingAlgebra.quasiROperator_mem_map₂_mk_weylLatticeOver_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiROperator_mem_map₂_mk_chevalleyTwist_iff`:
  `Θ` preserves `L ⊗ V_R(λ)` and `^ωV_R(λ) ⊗ L`.

There is a version of each statement about `Θ` for `Θ^L`, with `lusztigQuasiROperator` in the name.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §24.1 and §27.3.
* H. Bao and W. Wang, *Canonical bases in tensor products revisited*, Amer. J. Math. 138 (2016),
  Lemma 2.2 to Proposition 2.6.
-/

public section

open LaurentPolynomial Submodule TensorProduct TauCeti.BialgebraModule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y}

section Words

variable {q : K}

local notation "U" => QuantizedEnvelopingAlgebra D q
-- The divided powers `Eᵢ^(r)` and `Fᵢ^(r)`.
local notation "𝐄 " i:max n:max => quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n
local notation "𝐅 " i:max n:max => quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n

variable {A : Type*} [CommRing A] [Algebra A K]

omit [DecidableEq ι] in
/-- If `b'ᵢ g = g bᵢ` for all `i`, and `g` fixes all `x j`, then `g` maps the span of the words in
the `bᵢ^(r)` on the `x j` with `j ∈ s` onto the span of the words in the `b'ᵢ^(r)` on them. -/
private theorem map_iSup_wordLattice_quantumDividedPower {V J : Type*} [AddCommGroup V]
    [Module K V] [Module A V] [IsScalarTower A K V] (s : Set J)
    {g : Module.End K V} {b b' : ι → Module.End K V}
    (hb : ∀ i y, b' i (g y) = g (b i y)) {x : J → V} (hx : ∀ j, g (x j) = x j) :
    (⨆ j ∈ s, wordLattice A (fun k : ι × ℕ =>
        quantumDividedPower (q ^ D.symmetrizer k.1) (b k.1) k.2) (x j)).map (g.restrictScalars A) =
      ⨆ j ∈ s, wordLattice A (fun k : ι × ℕ =>
        quantumDividedPower (q ^ D.symmetrizer k.1) (b' k.1) k.2) (x j) := by
  refine (map_iSup_wordLattice (F' := fun k : ι × ℕ =>
    quantumDividedPower (q ^ D.symmetrizer k.1) (b' k.1) k.2) g (fun k y => ?_) s x).trans
      (by simp only [hx])
  simpa only [Module.End.smul_def, RingHom.id_apply] using
    g.map_quantumDividedPower_smul (x := b k.1) (x' := b' k.1)
      (fun y => by rw [Module.End.smul_def, Module.End.smul_def, hb]) (q ^ D.symmetrizer k.1) k.2 y

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] [Module A M] [IsScalarTower A K M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N] [Module A N] [IsScalarTower A K N]

-- The lattice spanned by the vectors `m ⊗ n` with `m ∈ L` and `n ∈ P`.
local notation:70 L:70 " ⊠ " P:71 =>
  map₂ (LinearMap.restrictScalars₁₂ A A (TensorProduct.mk K M N)) L P

/-! ### The operators `Θ^L` and `Θ` preserve the lattices -/

section QuasiR

variable (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1) (h : IsQuasiRFinite D q M N)

omit [Module A N] [IsScalarTower A K N] in
/-- An `A`-submodule with image itself under `Θ^L` is also its own preimage under `Θ^L` and `Θ`. -/
private theorem mem_iff_of_map_eq {T : Submodule A (M ⊗[K] N)}
    (hT : T.map ((lusztigQuasiROperator hq hq2 h).restrictScalars A) = T) (x : M ⊗[K] N) :
    (lusztigQuasiROperator hq hq2 h x ∈ T ↔ x ∈ T) ∧ (quasiROperator hq hq2 h x ∈ T ↔ x ∈ T) := by
  have hL (x : M ⊗[K] N) : lusztigQuasiROperator hq hq2 h x ∈ T ↔ x ∈ T := by
    conv_lhs => rw [← hT]
    rw [← SetLike.mem_coe, Submodule.map_coe, LinearMap.coe_restrictScalars]
    exact (Function.LeftInverse.injective
      (quasiROperator_lusztigQuasiROperator hq hq2 h)).mem_set_image
  exact ⟨hL x, by rw [← hL, lusztigQuasiROperator_quasiROperator]⟩

variable (hA : ∀ i (j : ℤ), (q ^ D.symmetrizer i) ^ j ∈ Set.range (algebraMap A K))
include hA

private theorem map_lusztigQuasiROperator_map₂_mk_wordLattice_f {L : Submodule A M}
    (hL : ∀ i r, ∀ m ∈ L, 𝐅 i r • m ∈ L) {μ : X} {n₀ : N} (hn₀ : n₀ ∈ weightSpace D q N μ)
    (he : ∀ i, e D q i • n₀ = 0) :
    (L ⊠ wordLattice A (fun k : ι × ℕ => Algebra.lsmul K K N (𝐅 k.1 k.2)) n₀).map
        ((lusztigQuasiROperator hq hq2 h).restrictScalars A) =
      L ⊠ wordLattice A (fun k : ι × ℕ => Algebra.lsmul K K N (𝐅 k.1 k.2)) n₀ := by
  have hs : ∀ i r, ∀ m ∈ (L : Set M), 𝐅 i r • m ∈ span A (L : Set M) := by simpa using hL
  have h1 := map₂_mk_wordLattice_f_eq_iSup (fun i => by simpa using hA i 1) (κ := simpleK D q)
    (fun i => .inr (by rw [f_mul_simpleK, D.cartan_apply_self, zpow_ofNat]))
    (fun _ _ hn i => exists_simpleK_smul_eq (hA i) hn) hs hn₀
  have h2 := map₂_mk_wordLattice_f_eq_iSup_tensorAction (M := M) (N := N) hA hs hn₀
  rw [span_eq] at h1 h2
  conv_lhs => rw [h1]
  rw [h2]
  simp only [map_quantumDividedPower]
  exact map_iSup_wordLattice_quantumDividedPower _
    (tensorAction_f_lusztigQuasiROperator hq hq2 h)
    fun m => lusztigQuasiROperator_tmul_of_e_smul_eq_zero hq hq2 h m he

private theorem map_lusztigQuasiROperator_map₂_mk_wordLattice_e {L : Submodule A N}
    (hL : ∀ i r, ∀ n ∈ L, 𝐄 i r • n ∈ L) {μ : X} {m₀ : M} (hm₀ : m₀ ∈ weightSpace D q M μ)
    (hf : ∀ i, f D q i • m₀ = 0) :
    (wordLattice A (fun k : ι × ℕ => Algebra.lsmul K K M (𝐄 k.1 k.2)) m₀ ⊠ L).map
        ((lusztigQuasiROperator hq hq2 h).restrictScalars A) =
      wordLattice A (fun k : ι × ℕ => Algebra.lsmul K K M (𝐄 k.1 k.2)) m₀ ⊠ L := by
  have hs : ∀ i r, ∀ n ∈ (L : Set N), 𝐄 i r • n ∈ span A (L : Set N) := by simpa using hL
  have h1 := map₂_mk_wordLattice_e_eq_iSup (fun i => by simpa using hA i 1) (κ := simpleKInv D q)
    (fun i => .inr (by rw [e_mul_simpleKInv, D.cartan_apply_self, zpow_ofNat]))
    (fun _ _ hm i => exists_simpleKInv_smul_eq (hA i) hm) hs hm₀
  have h2 := map₂_mk_wordLattice_e_eq_iSup_tensorAction (M := M) (N := N) hA hs hm₀
  rw [span_eq] at h1 h2
  conv_lhs => rw [h1]
  rw [h2]
  simp only [map_quantumDividedPower]
  exact map_iSup_wordLattice_quantumDividedPower _
    (tensorAction_e_lusztigQuasiROperator hq hq2 h)
    fun n => lusztigQuasiROperator_tmul_of_f_smul_eq_zero hq hq2 h n hf

/-! #### Words in the `Fᵢ^(r)` on a vector killed by every `Eᵢ` -/

/-- **`Θ^L` preserves `L ⊗ P`**, and so does its inverse, if all integer powers of the `qᵢ` come
from `A`. Here `L ⊆ M` is an `A`-submodule stable under all `Fᵢ^(r)`, and `P ⊆ N` is the `A`-span of
the words in the `Fᵢ^(r)` on a weight vector killed by every `Eᵢ`. -/
theorem lusztigQuasiROperator_mem_map₂_mk_wordLattice_f_iff
    {L : Submodule A M} (hL : ∀ i r, ∀ m ∈ L, 𝐅 i r • m ∈ L) {μ : X} {n₀ : N}
    (hn₀ : n₀ ∈ weightSpace D q N μ) (he : ∀ i, e D q i • n₀ = 0) (x : M ⊗[K] N) :
    lusztigQuasiROperator hq hq2 h x ∈
        L ⊠ wordLattice A (fun k : ι × ℕ => Algebra.lsmul K K N (𝐅 k.1 k.2)) n₀ ↔
      x ∈ L ⊠ wordLattice A (fun k : ι × ℕ => Algebra.lsmul K K N (𝐅 k.1 k.2)) n₀ :=
  (mem_iff_of_map_eq hq hq2 h
    (map_lusztigQuasiROperator_map₂_mk_wordLattice_f hq hq2 h hA hL hn₀ he) x).1

/-- **`Θ` preserves `L ⊗ P`**, and so does its inverse, if all integer powers of the `qᵢ` come from
`A`. Here `L ⊆ M` is an `A`-submodule stable under all `Fᵢ^(r)`, and `P ⊆ N` is the `A`-span of the
words in the `Fᵢ^(r)` on a weight vector killed by every `Eᵢ`. -/
theorem quasiROperator_mem_map₂_mk_wordLattice_f_iff
    {L : Submodule A M} (hL : ∀ i r, ∀ m ∈ L, 𝐅 i r • m ∈ L) {μ : X} {n₀ : N}
    (hn₀ : n₀ ∈ weightSpace D q N μ) (he : ∀ i, e D q i • n₀ = 0) (x : M ⊗[K] N) :
    quasiROperator hq hq2 h x ∈
        L ⊠ wordLattice A (fun k : ι × ℕ => Algebra.lsmul K K N (𝐅 k.1 k.2)) n₀ ↔
      x ∈ L ⊠ wordLattice A (fun k : ι × ℕ => Algebra.lsmul K K N (𝐅 k.1 k.2)) n₀ :=
  (mem_iff_of_map_eq hq hq2 h
    (map_lusztigQuasiROperator_map₂_mk_wordLattice_f hq hq2 h hA hL hn₀ he) x).2

/-! #### Words in the `Eᵢ^(r)` on a vector killed by every `Fᵢ` -/

/-- **`Θ^L` preserves `P ⊗ L`**, and so does its inverse, if all integer powers of the `qᵢ` come
from `A`. Here `L ⊆ N` is an `A`-submodule stable under all `Eᵢ^(r)`, and `P ⊆ M` is the `A`-span of
the words in the `Eᵢ^(r)` on a weight vector killed by every `Fᵢ`. -/
theorem lusztigQuasiROperator_mem_map₂_mk_wordLattice_e_iff
    {L : Submodule A N} (hL : ∀ i r, ∀ n ∈ L, 𝐄 i r • n ∈ L) {μ : X} {m₀ : M}
    (hm₀ : m₀ ∈ weightSpace D q M μ) (hf : ∀ i, f D q i • m₀ = 0) (x : M ⊗[K] N) :
    lusztigQuasiROperator hq hq2 h x ∈
        wordLattice A (fun k : ι × ℕ => Algebra.lsmul K K M (𝐄 k.1 k.2)) m₀ ⊠ L ↔
      x ∈ wordLattice A (fun k : ι × ℕ => Algebra.lsmul K K M (𝐄 k.1 k.2)) m₀ ⊠ L :=
  (mem_iff_of_map_eq hq hq2 h
    (map_lusztigQuasiROperator_map₂_mk_wordLattice_e hq hq2 h hA hL hm₀ hf) x).1

/-- **`Θ` preserves `P ⊗ L`**, and so does its inverse, if all integer powers of the `qᵢ` come from
`A`. Here `L ⊆ N` is an `A`-submodule stable under all `Eᵢ^(r)`, and `P ⊆ M` is the `A`-span of the
words in the `Eᵢ^(r)` on a weight vector killed by every `Fᵢ`. -/
theorem quasiROperator_mem_map₂_mk_wordLattice_e_iff
    {L : Submodule A N} (hL : ∀ i r, ∀ n ∈ L, 𝐄 i r • n ∈ L) {μ : X} {m₀ : M}
    (hm₀ : m₀ ∈ weightSpace D q M μ) (hf : ∀ i, f D q i • m₀ = 0) (x : M ⊗[K] N) :
    quasiROperator hq hq2 h x ∈
        wordLattice A (fun k : ι × ℕ => Algebra.lsmul K K M (𝐄 k.1 k.2)) m₀ ⊠ L ↔
      x ∈ wordLattice A (fun k : ι × ℕ => Algebra.lsmul K K M (𝐄 k.1 k.2)) m₀ ⊠ L :=
  (mem_iff_of_map_eq hq hq2 h
    (map_lusztigQuasiROperator_map₂_mk_wordLattice_e hq hq2 h hA hL hm₀ hf) x).2

end QuasiR

end Words

/-! ### The lattices `V_R(λ)` and their Chevalley twists -/

section Weyl

variable [Algebra ℤ[T;T⁻¹] K] {lam : X}

local notation "v" => laurentParameter K

variable {R : Type*} [CommRing R] [Algebra R K] [Algebra ℤ[T;T⁻¹] R] [IsScalarTower ℤ[T;T⁻¹] R K]

variable (hv2 : ∀ i, (laurentParameter K ^ D.symmetrizer i) ^ 2 ≠ 1)

section Right

variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D (laurentParameter K)) M] [Module R M]
  [IsScalarTower R K M]

/-- **`Θ^L` preserves `L ⊗ V_R(λ)`**, and so does its inverse, if the `R`-submodule `L ⊆ M` is
stable under all `Fᵢ^(r)`. For instance `L` is the `R`-span of the basis of a based module `M`. -/
theorem lusztigQuasiROperator_mem_map₂_mk_weylLatticeOver_iff
    {L : Submodule R M}
    (hL : ∀ i r, ∀ m ∈ L, quantumDividedPower (v ^ D.symmetrizer i) (f D v i) r • m ∈ L)
    (x : M ⊗[K] IrreducibleIntegrable D v lam) :
    lusztigQuasiROperator (laurentParameter_ne_zero K) hv2
        (.of_positive isPositiveLocallyFinite_irreducibleIntegrable) x ∈
        map₂ ((TensorProduct.mk K M _).restrictScalars₁₂ R R) L (weylLatticeOver D K lam R) ↔
      x ∈ map₂ ((TensorProduct.mk K M _).restrictScalars₁₂ R R) L (weylLatticeOver D K lam R) := by
  rw [weylLatticeOver_eq_wordLattice]
  exact lusztigQuasiROperator_mem_map₂_mk_wordLattice_f_iff _ hv2 _
    (fun _ => laurentParameter_pow_zpow_mem_range _) hL highestVector_mem_weightSpace
    e_smul_highestVector x

/-- **`Θ` preserves `L ⊗ V_R(λ)`**, and so does its inverse, if the `R`-submodule `L ⊆ M` is stable
under all `Fᵢ^(r)`. For instance `L` is the `R`-span of the basis of a based module `M`. -/
theorem quasiROperator_mem_map₂_mk_weylLatticeOver_iff
    {L : Submodule R M}
    (hL : ∀ i r, ∀ m ∈ L, quantumDividedPower (v ^ D.symmetrizer i) (f D v i) r • m ∈ L)
    (x : M ⊗[K] IrreducibleIntegrable D v lam) :
    quasiROperator (laurentParameter_ne_zero K) hv2
        (.of_positive isPositiveLocallyFinite_irreducibleIntegrable) x ∈
        map₂ ((TensorProduct.mk K M _).restrictScalars₁₂ R R) L (weylLatticeOver D K lam R) ↔
      x ∈ map₂ ((TensorProduct.mk K M _).restrictScalars₁₂ R R) L (weylLatticeOver D K lam R) := by
  rw [weylLatticeOver_eq_wordLattice]
  exact quasiROperator_mem_map₂_mk_wordLattice_f_iff _ hv2 _
    (fun _ => laurentParameter_pow_zpow_mem_range _) hL highestVector_mem_weightSpace
    e_smul_highestVector x

end Right

section Left

variable [Module R (ChevalleyTwist D (laurentParameter K)
    (IrreducibleIntegrable D (laurentParameter K) lam))]
  [IsScalarTower R K (ChevalleyTwist D (laurentParameter K)
    (IrreducibleIntegrable D (laurentParameter K) lam))]

local notation "ω" => chevalleyTwist D v (IrreducibleIntegrable D v lam)

variable {N : Type*} [AddCommGroup N] [Module K N]
  [Module (QuantizedEnvelopingAlgebra D (laurentParameter K)) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D (laurentParameter K)) N] [Module R N]
  [IsScalarTower R K N]

/-- **`Θ^L` preserves `^ωV_R(λ) ⊗ L`**, and so does its inverse, if the `R`-submodule `L ⊆ N` is
stable under all `Eᵢ^(r)`. Here `^ωV_R(λ)` is `V_R(λ)` in the Chevalley twist of `V(λ)`. -/
theorem lusztigQuasiROperator_mem_map₂_mk_chevalleyTwist_iff
    {L : Submodule R N}
    (hL : ∀ i r, ∀ n ∈ L, quantumDividedPower (v ^ D.symmetrizer i) (e D v i) r • n ∈ L)
    (x : ChevalleyTwist D v (IrreducibleIntegrable D v lam) ⊗[K] N) :
    lusztigQuasiROperator (laurentParameter_ne_zero K) hv2
        (.chevalleyTwist_of_positive isPositiveLocallyFinite_irreducibleIntegrable) x ∈
        map₂ ((TensorProduct.mk K _ N).restrictScalars₁₂ R R)
          ((weylLatticeOver D K lam R).map ((ω).toLinearMap.restrictScalars R)) L ↔
      x ∈ map₂ ((TensorProduct.mk K _ N).restrictScalars₁₂ R R)
          ((weylLatticeOver D K lam R).map ((ω).toLinearMap.restrictScalars R)) L := by
  rw [map_chevalleyTwist_weylLatticeOver]
  exact lusztigQuasiROperator_mem_map₂_mk_wordLattice_e_iff _ hv2 _
    (fun _ => laurentParameter_pow_zpow_mem_range _) hL (μ := -lam) (by simp) (by simp) x

/-- **`Θ` preserves `^ωV_R(λ) ⊗ L`**, and so does its inverse, if the `R`-submodule `L ⊆ N` is
stable under all `Eᵢ^(r)`. Here `^ωV_R(λ)` is `V_R(λ)` in the Chevalley twist of `V(λ)`. -/
theorem quasiROperator_mem_map₂_mk_chevalleyTwist_iff
    {L : Submodule R N}
    (hL : ∀ i r, ∀ n ∈ L, quantumDividedPower (v ^ D.symmetrizer i) (e D v i) r • n ∈ L)
    (x : ChevalleyTwist D v (IrreducibleIntegrable D v lam) ⊗[K] N) :
    quasiROperator (laurentParameter_ne_zero K) hv2
        (.chevalleyTwist_of_positive isPositiveLocallyFinite_irreducibleIntegrable) x ∈
        map₂ ((TensorProduct.mk K _ N).restrictScalars₁₂ R R)
          ((weylLatticeOver D K lam R).map ((ω).toLinearMap.restrictScalars R)) L ↔
      x ∈ map₂ ((TensorProduct.mk K _ N).restrictScalars₁₂ R R)
          ((weylLatticeOver D K lam R).map ((ω).toLinearMap.restrictScalars R)) L := by
  rw [map_chevalleyTwist_weylLatticeOver]
  exact quasiROperator_mem_map₂_mk_wordLattice_e_iff _ hv2 _
    (fun _ => laurentParameter_pow_zpow_mem_range _) hL (μ := -lam) (by simp) (by simp) x

end Left

end Weyl

end TauCeti.QuantizedEnvelopingAlgebra
