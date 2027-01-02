/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.LinearAlgebra.PiTensorProduct.Hom
import TauCeti.NumberTheory.Padics.SpecialLinearGroup.FirstCongruence
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Unitriangular

/-!
# Symmetric powers of `K²` are absolutely irreducible on open subgroups of `SL₂(ℤ_p)`

Let `K` be a field of characteristic zero receiving a ring homomorphism from `ℤ_p`, for instance a
finite extension of `ℚ_p`. An open subgroup `G` of `SL₂(ℤ_p)` acts on `Symᵏ(K²)` through
`SL₂(ℤ_p) → SL₂(K)`, and this file shows that the operators by which `G` acts span all of
`End_K(Symᵏ(K²))`: the representation is absolutely irreducible. The same holds for an open
subgroup of `SL₂(ℤ_p)^ι`, `ι` finite, acting on `W_k = ⨂ᵢ Sym^{kᵢ}(K²)` factor by factor; the first
congruence subgroups `G₁ ≤ SL₂(ℤ_p)` and `G₁^ι` are the examples that matter.

Consequently every `K`-algebra homomorphism from `K ⊗_{ℤ_p} ℤ_p[[G]]` to `End_K(W_k)` through
which the group elements act by this representation is surjective, so that
`K[[G]] / Ann(W_k) ≅ End_K(W_k)`. This is the surjectivity half of the algebraic Peter–Weyl theorem
for `G₁^m` of Fu and of Ardakov–Wadsley, which computes the maximal `W_k`-quotient of `K[[G]]`.

No hypothesis on `p` is needed. An open subgroup of `SL₂(ℤ_p)` contains every matrix congruent to
`1` modulo some `p ^ m`, hence the transvections `!![1, p ^ m * i; 0, 1]` and
`!![1, 0; p ^ m * i, 1]` for `i = 0, …, k`, whose parameters are distinct in `K`. So the criterion
`TauCeti.span_range_symPowerRep_comp_eq_top` applies. For the product, an open subgroup of
`SL₂(ℤ_p)^ι` contains the product of the open subgroups of `SL₂(ℤ_p)` it meets in each factor,
and the factorwise operators then span by `PiTensorProduct.span_range_map_eq_top`.

## Main definitions

* `TauCeti.symPowerSubgroupRep`: the representation `g ↦ Symᵏ(g)` of a subgroup `G` of
  `SL_n(ℤ_p)` on `Symᵏ(Kⁿ)`, for a commutative `ℚ_p`-algebra `K`.

## Main results

* `TauCeti.span_range_symPowerRep_specialLinearGroupMap_eq_top`: an open subgroup of `SL₂(ℤ_p)`
  acts on `Symᵏ(K²)` with image spanning `End_K(Symᵏ(K²))`.
* `TauCeti.span_range_symPowerSubgroupRep_eq_top`: the same for `symPowerSubgroupRep`, over a
  field `K` over `ℚ_p`.
* `TauCeti.span_range_piTensorProduct_map_symPowerRep_eq_top`: an open subgroup of `SL₂(ℤ_p)^ι`
  acts on `⨂ᵢ Sym^{kᵢ}(K²)` with image spanning its endomorphisms.
* `TauCeti.surjective_of_apply_one_tmul_of_eq_piTensorProduct_map`: so a `K`-algebra map
  `K ⊗_{ℤ_p} ℤ_p[[G]] → End_K(⨂ᵢ Sym^{kᵢ}(K²))` extending this action is surjective.

## References

* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Ann. of Math. (2) 200
  (2024), 123–152, §6, (32).
* K. Ardakov and S. Wadsley, *On irreducible representations of compact `p`-adic analytic
  groups*, Ann. of Math. (2) 178 (2013), 453–557, §§11.2–11.3.
-/

public section

open Matrix Topology
open scoped TensorProduct

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℤ_[p] K]

/-- **`Symᵏ(K²)` is absolutely irreducible on an open subgroup of `SL₂(ℤ_p)`.** For a field `K` of
characteristic zero with a ring homomorphism `ℤ_p → K` and an open subgroup `H` of `SL₂(ℤ_p)`, the
operators by which `H` acts on `Symᵏ(K²)` through `SL₂(ℤ_p) → GL₂(K)` span all `K`-linear
endomorphisms. -/
theorem span_range_symPowerRep_specialLinearGroupMap_eq_top
    {H : Subgroup (SpecialLinearGroup (Fin 2) ℤ_[p])}
    (hH : IsOpen (H : Set (SpecialLinearGroup (Fin 2) ℤ_[p]))) (k : ℕ) :
    Submodule.span K (Set.range fun h : H ↦ symPowerRep K 2 k
      (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[p] K) h))) = ⊤ := by
  obtain ⟨m, hm⟩ := exists_setOf_pow_dvd_sub_one_subset (hH.mem_nhds H.one_mem)
  -- The transvections with parameter `p ^ m * i` are congruent to `1` modulo `p ^ m`.
  have hmem {a b : Fin 2} (hab : a ≠ b) (i : ℕ) :
      SpecialLinearGroup.transvection hab ((p ^ m * i : ℕ) : ℤ_[p]) ∈ H := by
    refine hm fun a' b' ↦ ?_
    rw [SpecialLinearGroup.transvection_coe, add_sub_cancel_left, Matrix.single_apply]
    split_ifs
    · exact ⟨i, by push_cast; ring⟩
    · exact dvd_zero _
  let φ : H →* GL (Fin 2) K := SpecialLinearGroup.toGL.comp
    ((SpecialLinearGroup.map (algebraMap ℤ_[p] K)).comp H.subtype)
  have hφ {a b : Fin 2} (hab : a ≠ b) (i : ℕ) : (φ ⟨_, hmem hab i⟩ : Matrix (Fin 2) (Fin 2) K) =
      transvection a b ((p ^ m * i : ℕ) : K) := by
    simp [φ, SpecialLinearGroup.transvection_coe, transvection]
  -- In characteristic zero the parameters `p ^ m * i`, `i ≤ k`, are distinct.
  have hx : Function.Injective fun i : Fin (k + 1) ↦ ((p ^ m * i : ℕ) : K) := fun i j hij ↦
    Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos m)
      (Nat.cast_injective hij))
  exact span_range_symPowerRep_comp_eq_top φ
    (fun n hn ↦ Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne') hx
    (fun i ↦ ⟨_, hφ (by decide) i⟩) (fun i ↦ ⟨_, hφ (by decide) i⟩)

/-- **`W_k = ⨂ᵢ Sym^{kᵢ}(K²)` is absolutely irreducible on an open subgroup of `SL₂(ℤ_p)^ι`.** For
a finite `ι`, a field `K` of characteristic zero with a ring homomorphism `ℤ_p → K` and an open
subgroup `H` of `SL₂(ℤ_p)^ι`, the operators `⨂ᵢ Sym^{kᵢ}(hᵢ)`, `h ∈ H`, span all `K`-linear
endomorphisms of `⨂ᵢ Sym^{kᵢ}(K²)`. -/
theorem span_range_piTensorProduct_map_symPowerRep_eq_top {ι : Type*} [Finite ι]
    {H : Subgroup (ι → SpecialLinearGroup (Fin 2) ℤ_[p])}
    (hH : IsOpen (H : Set (ι → SpecialLinearGroup (Fin 2) ℤ_[p]))) (k : ι → ℕ) :
    Submodule.span K (Set.range fun h : H ↦ PiTensorProduct.map fun i ↦ symPowerRep K 2 (k i)
      (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[p] K) (h.val i)))) = ⊤ := by
  classical
  -- `H` contains the product of the open subgroups `Hᵢ` of `SL₂(ℤ_p)` it meets in each factor.
  let Hi (i : ι) := H.comap (MonoidHom.mulSingle _ i)
  have hHi (i : ι) : IsOpen (Hi i : Set (SpecialLinearGroup (Fin 2) ℤ_[p])) :=
    hH.preimage (continuous_mulSingle i)
  have hpi : Subgroup.pi Set.univ Hi ≤ H :=
    Subgroup.pi_le_iff.mpr fun i ↦ Subgroup.map_comap_le _ _
  let ρ (i : ι) (g : SpecialLinearGroup (Fin 2) ℤ_[p]) := symPowerRep K 2 (k i)
    (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[p] K) g))
  refine eq_top_iff.mpr ((PiTensorProduct.span_range_map_eq_top
    (g := fun i (h : Hi i) ↦ ρ i h) fun i ↦
      span_range_symPowerRep_specialLinearGroupMap_eq_top (hHi i) (k i)).ge.trans
    (Submodule.span_mono ?_))
  rintro _ ⟨h, rfl⟩
  exact ⟨⟨fun i ↦ h i, hpi fun i _ ↦ (h i).property⟩, rfl⟩

/-- **The Iwasawa algebra of an open subgroup of `SL₂(ℤ_p)^ι` maps onto `End_K(W_k)`.** Let `H`
be an open subgroup of `SL₂(ℤ_p)^ι`, `ι` finite, and `W_k = ⨂ᵢ Sym^{kᵢ}(K²)` for a field `K` of
characteristic zero with a ring homomorphism `ℤ_p → K`. Every `K`-algebra homomorphism
`Φ : K ⊗_{ℤ_p} ℤ_p[[H]] → End_K(W_k)` through which each `h ∈ H` acts by `⨂ᵢ Sym^{kᵢ}(hᵢ)` is
surjective, so `K[[H]]` modulo the annihilator `ker Φ` of `W_k` is `End_K(W_k)`. -/
theorem surjective_of_apply_one_tmul_of_eq_piTensorProduct_map {ι : Type*} [Finite ι]
    {H : Subgroup (ι → SpecialLinearGroup (Fin 2) ℤ_[p])}
    (hH : IsOpen (H : Set (ι → SpecialLinearGroup (Fin 2) ℤ_[p]))) (k : ι → ℕ)
    (Φ : K ⊗[ℤ_[p]] completedGroupAlgebra ℤ_[p] H →ₐ[K]
      Module.End K (⨂[K] i, Sym[K]^(k i)(Fin 2 → K)))
    (hΦ : ∀ h : H, Φ (1 ⊗ₜ completedGroupAlgebra.of ℤ_[p] H h) =
      PiTensorProduct.map fun i ↦ symPowerRep K 2 (k i)
        (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[p] K) (h.val i)))) :
    Function.Surjective Φ := by
  rw [← AlgHom.range_eq_top, ← Algebra.toSubmodule_eq_top, eq_top_iff,
    ← span_range_piTensorProduct_map_symPowerRep_eq_top hH k, Submodule.span_le]
  rintro _ ⟨h, rfl⟩
  exact ⟨_, hΦ h⟩

end

/-! ### The representation of a subgroup of `SL_n(ℤ_p)` on `Symᵏ(Kⁿ)` -/

section SubgroupRep

variable (K : Type*) [CommRing K] [Algebra ℚ_[p] K]

/-- The representation `g ↦ Symᵏ(g)` of a subgroup `G` of `SL_n(ℤ_p)` on `Symᵏ(Kⁿ)`, through
`SL_n(ℤ_p) → GL_n(K)`. -/
noncomputable def symPowerSubgroupRep {n : ℕ} (G : Subgroup (SpecialLinearGroup (Fin n) ℤ_[p]))
    (k : ℕ) : Representation K G (Sym[K]^k(Fin n → K)) :=
  (symPowerRep K n k).comp (SpecialLinearGroup.toGL.comp
    ((SpecialLinearGroup.map ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom)).comp G.subtype))

/-- `g ∈ G` acts on `Symᵏ(Kⁿ)` by `Symᵏ` of its image in `GL_n(K)`. -/
@[simp]
theorem symPowerSubgroupRep_apply {n : ℕ} (G : Subgroup (SpecialLinearGroup (Fin n) ℤ_[p]))
    (k : ℕ) (g : G) :
    symPowerSubgroupRep K G k g = symPowerRep K n k (SpecialLinearGroup.toGL
      (SpecialLinearGroup.map ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom)
        (g : SpecialLinearGroup (Fin n) ℤ_[p]))) :=
  (rfl)

end SubgroupRep

/-- **`Symᵏ(K²)` is absolutely irreducible on an open subgroup.** On an open subgroup `G` of
`SL₂(ℤ_p)`, the operators `Symᵏ(g)`, `g ∈ G`, span `End_K(Symᵏ(K²))`. -/
theorem span_range_symPowerSubgroupRep_eq_top (K : Type*) [Field K] [Algebra ℚ_[p] K]
    {G : Subgroup (SpecialLinearGroup (Fin 2) ℤ_[p])}
    (hG : IsOpen (G : Set (SpecialLinearGroup (Fin 2) ℤ_[p]))) (k : ℕ) :
    Submodule.span K (Set.range (symPowerSubgroupRep K G k)) = ⊤ := by
  let : Algebra ℤ_[p] K := ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom).toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  -- `symPowerSubgroupRep` acts through `ℤ_p → ℚ_p → K`, the algebra map of the local instance.
  have h := span_range_symPowerRep_specialLinearGroupMap_eq_top (K := K) hG k
  convert h using 3
  ext g : 1
  rw [symPowerSubgroupRep_apply, RingHom.algebraMap_toAlgebra]

end TauCeti
