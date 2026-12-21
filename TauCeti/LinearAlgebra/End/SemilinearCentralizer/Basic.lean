/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Module.LinearMap.Iterate
public import TauCeti.LinearAlgebra.LinearIndependent.Semilinear
import Mathlib.FieldTheory.Fixed
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RepresentationTheory.GaloisDescent.Cyclic

/-!
# The centralizer of a semilinear map

Let `σ` be an endomorphism of a commutative semiring `E` fixing the image of `F`, and let
`φ : V → V` be `σ`-semilinear. The `E`-linear endomorphisms of `V` commuting with `φ` form an
`F`-subalgebra `semilinearCentralizer F σ hσ φ` of `Module.End E V`. It is not an `E`-submodule
in general: for `φ = σ` on `V = E`, multiplication by `a ∈ E` lies in it only when `σ a = a`.

For a Frobenius `φ` on the crystalline cohomology of a variety over a `p`-adic field, the unit
group of this centralizer is the group of automorphisms of the underlying `φ`-module. Hodge
filtrations giving isomorphic filtered `φ`-modules form one orbit of this group, so its dimension
bounds the dimension of that orbit. The main result is the dimension bound of Lawrence and
Venkatesh: for finite-dimensional `V` over `E`, if the image of `F` contains all fixed elements
and `φ` has spanning range,
then `dim_F Z(φ) ≤ (dim_E V)²` (`finrank_semilinearCentralizer_le`). The bound needs neither
finiteness of `E` over `F` nor finiteness of the order of `σ`. Its proof shows that elements of
`Z(φ)` that are linearly independent over `F` stay linearly independent over `E` in
`Module.End E V` (`linearIndependent_of_semilinearCentralizer`).

Suppose the scalar automorphism has finite order `e`, `φ` is bijective, and the image of the
coefficient semiring `F` in `E` is the fixed field. Extending scalars to `E` identifies
`Z(φ)` with the ordinary centralizer of the linear iterate `φᵉ`
(`semilinearCentralizerBaseChangeEquiv`). When `F` is a field, their cardinal ranks agree
for arbitrary `V` (`rank_semilinearCentralizer_eq_rank_centralizer_iterate`).
The finrank equality follows by applying `Cardinal.toNat`.

For a finite isocrystal `D`, `TauCeti.FiniteIsocrystal.mem_range_endRingHom` describes the same
endomorphisms as the image of the endomorphism ring of `D`.

## Main definitions

* `TauCeti.semilinearCentralizer F σ hσ φ`: the `F`-subalgebra of `Module.End E V` of
  endomorphisms commuting with the `σ`-semilinear map `φ`.
* `TauCeti.semilinearCentralizerBaseChangeEquiv`: scalar extension identifies the centralizer
  with that of the linear iterate for a finite-order twist and a bijective semilinear map.

## Main results

* `TauCeti.semilinearCentralizer.toSubmonoid_le_of_iterate`: the multiplicative centralizer
  inclusion under a semilinear iteration equation, with its concrete semilinear-iterate form
  `TauCeti.semilinearCentralizer_subset_semilinearCentralizer_iterate`.
* `TauCeti.rank_semilinearCentralizer_le_rank_semilinearCentralizer_iterate`: for spanning range,
  comparison of the two ranks when the coefficient semiring changes along an iterate.
* `TauCeti.rank_semilinearCentralizer_iterate_eq_rank_centralizer_linearIterate`: the
  rank formula starting at a semilinear iterate with finite-order scalar twist.
* `LinearEquiv.mem_centralizer_linearIterate_iff_conj_iterate`: the centralizer of a linear iterate
  consists of the endomorphisms fixed by the same iterate of conjugation.
* `TauCeti.semilinearCentralizer_liftBaseChange_injective`: injectivity of the scalar-extension
  map into endomorphisms for a semilinear map with spanning range.
* `TauCeti.rank_semilinearCentralizer_eq_rank_centralizer_iterate` and
  `TauCeti.finrank_semilinearCentralizer_eq_finrank_centralizer_iterate`: cardinal rank over
  the fixed field agrees with rank over the ambient field, with finrank as a corollary.
* `TauCeti.semilinearCentralizer_id`: for `σ = id` it is the centralizer of `φ`.
* `TauCeti.mulLeft_mem_semilinearCentralizer_iff`: for `φ = σ` on `E`, multiplication by `a`
  lies in `Z(σ)` exactly when `σ a = a`.
* `TauCeti.map_conjAlgEquiv_semilinearCentralizer`: conjugating by a linear equivalence `u`
  identifies `Z(φ)` with `Z(u φ u⁻¹)`.
* `TauCeti.linearIndependent_of_semilinearCentralizer`: linear independence over `F` in `Z(φ)`
  implies linear independence over `E`.
* `TauCeti.finrank_semilinearCentralizer_le`: `dim_F Z(φ) ≤ (dim_E V)²`, with its rank form
  `TauCeti.rank_semilinearCentralizer_le` and the resulting finite-dimensionality
  `TauCeti.finiteDimensional_semilinearCentralizer`.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §2.1, Lemma 2.1, and §6, proof of Lemma 6.2.
-/

public section

namespace TauCeti

section Semiring

variable (F : Type*) {E V W : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
  [AddCommMonoid V] [Module E V] [Module F V] [IsScalarTower F E V]
  [AddCommMonoid W] [Module E W] [Module F W] [IsScalarTower F E W]

/-- The centralizer `Z(φ)` of a `σ`-semilinear map `φ : V → V`: the `E`-linear endomorphisms of
`V` commuting with `φ`, as an `F`-subalgebra of `Module.End E V` for an `F`-algebra `E` on which
`σ` fixes the image of `F`. -/
def semilinearCentralizer (σ : E →+* E) (hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E a)
    (φ : V →ₛₗ[σ] V) : Subalgebra F (Module.End E V) where
  carrier := {f | ∀ v, f (φ v) = φ (f v)}
  mul_mem' {f g} hf hg v := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    simp [hf, hg]
  add_mem' {f g} hf hg v := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    simp [hf, hg]
  algebraMap_mem' a v := by
    simp only [Module.algebraMap_end_apply]
    exact (φ.map_smul_of_tower_of_map_algebraMap hσ a v).symm

variable {F}
variable {σ : E →+* E} {hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E a}
  {φ : V →ₛₗ[σ] V}

@[simp]
theorem mem_semilinearCentralizer_iff {f : Module.End E V} :
    f ∈ semilinearCentralizer F σ hσ φ ↔ ∀ v, f (φ v) = φ (f v) :=
  Iff.rfl

/-- Restricting coefficients along a tower of fixed scalars preserves the subalgebra
of endomorphisms commuting with the semilinear map. -/
theorem semilinearCentralizer_restrictScalars (K : Type*) [CommSemiring K] [Algebra F K]
    [Algebra K E] [Module K V] [IsScalarTower K E V]
    [IsScalarTower F K (Module.End E V)] (hK : ∀ a : K, σ (algebraMap K E a) = algebraMap K E a) :
    (semilinearCentralizer K σ hK φ).restrictScalars F = semilinearCentralizer F σ hσ φ := by
  ext f
  exact (mem_semilinearCentralizer_iff (F := K) (hσ := hK)).trans mem_semilinearCentralizer_iff.symm

/-- Membership in `Z(φ)` as an equality of `σ`-semilinear maps: `f ∘ φ = φ ∘ f`. -/
theorem mem_semilinearCentralizer_iff_comp {f : Module.End E V} :
    f ∈ semilinearCentralizer F σ hσ φ ↔ f ∘ₛₗ φ = φ ∘ₛₗ f := by
  simp [LinearMap.ext_iff]

variable (F) in
/-- For `σ = id`, the semilinear centralizer is the centralizer of `φ` in `Module.End E V`. -/
theorem semilinearCentralizer_id (φ : Module.End E V) :
    semilinearCentralizer F (RingHom.id E) (fun _ ↦ rfl) φ = Subalgebra.centralizer F {φ} := by
  ext f
  rw [mem_semilinearCentralizer_iff, Subalgebra.mem_centralizer_iff, Set.forall_mem_singleton]
  simp [LinearMap.ext_iff, eq_comm]

variable (F) in
/-- Multiplication by `a` on `E` commutes with `σ` exactly when `σ a = a`; so `Z(φ)` is not an
`E`-submodule of `Module.End E V` in general. -/
theorem mulLeft_mem_semilinearCentralizer_iff (a : E) :
    LinearMap.mulLeft E a ∈ semilinearCentralizer F σ hσ σ.toSemilinearMap ↔ σ a = a := by
  refine ⟨fun h ↦ ?_, fun h x ↦ by simp [h]⟩
  simpa [eq_comm] using h 1

/-- Conjugating by a linear equivalence `u : V ≃ W` carries `Z(φ)` onto `Z(u φ u⁻¹)`. -/
theorem map_conjAlgEquiv_semilinearCentralizer (u : V ≃ₗ[E] W) :
    (semilinearCentralizer F σ hσ φ).map (u.conjAlgEquiv F).toAlgHom =
      semilinearCentralizer F σ hσ
        ((u : V →ₗ[E] W) ∘ₛₗ φ ∘ₛₗ (u.symm : W →ₗ[E] V)) := by
  ext g
  simp only [Subalgebra.mem_map, mem_semilinearCentralizer_iff, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨f, hf, rfl⟩ w
    simp [LinearEquiv.conjAlgEquiv_apply, hf]
  · intro hg
    refine ⟨(u.conjAlgEquiv F).symm g, fun v ↦ ?_, by simp⟩
    simp only [LinearEquiv.symm_conjAlgEquiv, LinearEquiv.conjAlgEquiv_apply, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearEquiv.symm_symm,
          LinearEquiv.symm_apply_eq]
    simpa using hg (u v)

end Semiring

section Descent

variable {F E V : Type*} [CommRing F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
  {σ : E →+* E} {hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E a} {φ : V →ₛₗ[σ] V}

/-- **Descent for the semilinear centralizer.** If every element of `E` fixed by `σ` comes from
`F` and `φ` has spanning range, a family in `Z(φ)` linearly independent over `F` is linearly
independent over `E` in `Module.End E V`. -/
theorem linearIndependent_of_semilinearCentralizer
    (hfix : ∀ x : E, σ x = x → x ∈ (algebraMap F E).range)
    (hφ : Submodule.span E (Set.range φ) = ⊤)
    {ι : Type*} {f : ι → semilinearCentralizer F σ hσ φ} (hf : LinearIndependent F f) :
    LinearIndependent E fun i ↦ (f i : Module.End E V) :=
  linearIndependent_of_intertwining hfix hφ
    (fun i ↦ mem_semilinearCentralizer_iff.1 (f i).property) <| hf.map'
      (semilinearCentralizer F σ hσ φ).toSubmodule.subtype (Submodule.ker_subtype _)

/-- **Dimension of the semilinear centralizer** (Lawrence–Venkatesh, Lemma 2.1): if every element
of `E` fixed by `σ` comes from `F`, `φ` has spanning range, and `V` is finite-dimensional over `E`,
then `dim_F Z(φ) ≤ (dim_E V)²` as a
bound on the rank. -/
theorem rank_semilinearCentralizer_le [FiniteDimensional E V]
    (hfix : ∀ x : E, σ x = x → x ∈ (algebraMap F E).range)
    (hφ : Submodule.span E (Set.range φ) = ⊤) :
    Module.rank F (semilinearCentralizer F σ hσ φ) ≤ (Module.finrank E V ^ 2 : ℕ) := by
  rw [sq, ← Subalgebra.rank_toSubmodule]
  exact rank_le_of_intertwining hfix hφ fun _ ↦ (mem_semilinearCentralizer_iff (hσ := hσ)).1

/-- **Dimension of the semilinear centralizer** (Lawrence–Venkatesh, Lemma 2.1): if every element
of `E` fixed by `σ` comes from `F`, `φ` has spanning range and `V` has finite
dimension over `E`, `dim_F Z(φ) ≤ (dim_E V)²`. -/
theorem finrank_semilinearCentralizer_le [FiniteDimensional E V]
    (hfix : ∀ x : E, σ x = x → x ∈ (algebraMap F E).range)
    (hφ : Submodule.span E (Set.range φ) = ⊤) :
    Module.finrank F (semilinearCentralizer F σ hσ φ) ≤ Module.finrank E V ^ 2 :=
  Module.finrank_le_of_rank_le (rank_semilinearCentralizer_le hfix hφ)

end Descent

section Dimension

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
  {σ : E →+* E} {hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E a} {φ : V →ₛₗ[σ] V}

/-- The semilinear centralizer is finite-dimensional over `F` when `V` is finite-dimensional over
`E`, every element of `E` fixed by `σ` comes from `F` and `φ` has spanning range. -/
theorem finiteDimensional_semilinearCentralizer [FiniteDimensional E V]
    (hfix : ∀ x : E, σ x = x → x ∈ (algebraMap F E).range)
    (hφ : Submodule.span E (Set.range φ) = ⊤) :
    FiniteDimensional F (semilinearCentralizer F σ hσ φ) :=
  Module.finite_of_rank_le_nat (rank_semilinearCentralizer_le hfix hφ)

end Dimension

section Iterate

open Function

variable {F E V : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
  [AddCommMonoid V] [Module E V] [Module F V] [IsScalarTower F E V]

/-- Every commuting endomorphism also commutes with an iterate, even when the
centralizers are defined over different rings of fixed scalars. -/
theorem semilinearCentralizer.toSubmonoid_le_of_iterate
    {K : Type*} [CommSemiring K] [Algebra K E] [Module K V] [IsScalarTower K E V]
    {σ τ : E →+* E} {hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E a}
    {hτ : ∀ a : K, τ (algebraMap K E a) = algebraMap K E a}
    {φ : V →ₛₗ[σ] V} {ψ : V →ₛₗ[τ] V} {n : ℕ} (hψ : ⇑ψ = φ^[n]) :
    (semilinearCentralizer F σ hσ φ).toSubmonoid ≤
      (semilinearCentralizer K τ hτ ψ).toSubmonoid := by
  intro f hf
  have hf' : f ∈ semilinearCentralizer F σ hσ φ := by
    simpa only [Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring] using hf
  have hc : Function.Commute f φ := mem_semilinearCentralizer_iff.mp hf'
  have hg : f ∈ semilinearCentralizer K τ hτ ψ := by
    apply mem_semilinearCentralizer_iff.mpr
    rw [hψ]
    exact hc.iterate_right n
  simpa only [Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring] using hg

/-- Endomorphisms commuting with `φ` commute with the `n`-fold semilinear iterate,
even if the centralizers are taken over different fixed scalar semirings. -/
theorem semilinearCentralizer_subset_semilinearCentralizer_iterate
    {M : Type*} [CommSemiring M] [Algebra M E] [Module M V] [IsScalarTower M E V]
    {σ τ : E →+* E} (hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E a)
    (hτ : ∀ a : M, τ (algebraMap M E a) = algebraMap M E a)
    (φ : V →ₛₗ[σ] V) {n : ℕ} (hn : (σ : E → E)^[n] = τ) :
    (semilinearCentralizer F σ hσ φ : Set (Module.End E V)) ⊆
      semilinearCentralizer M τ hτ (φ.semilinearIterate hn) := by
  intro f hf
  have hf' : f ∈ (semilinearCentralizer F σ hσ φ).toSubmonoid := by
    simpa only [SetLike.mem_coe, Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring] using hf
  simpa only [SetLike.mem_coe, Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring] using
    semilinearCentralizer.toSubmonoid_le_of_iterate
      (K := M) (hσ := hσ) (hτ := hτ) (φ := φ) (ψ := φ.semilinearIterate hn)
      (φ.coe_semilinearIterate hn) hf'

/-- Endomorphisms commuting with a semilinear map commute with each linear iterate. -/
theorem semilinearCentralizer_le_centralizer_iterate {σ : E →+* E}
    (hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E a) (φ : V →ₛₗ[σ] V)
    {n : ℕ} (hn : (σ : E → E)^[n] = id) :
    semilinearCentralizer F σ hσ φ ≤
      (Subalgebra.centralizer E {φ.linearIterate hn}).restrictScalars F := by
  rw [← semilinearCentralizer_id E (φ.linearIterate hn)]
  intro f hf
  have hf' : f ∈ (semilinearCentralizer F σ hσ φ).toSubmonoid := by
    simpa only [Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring] using hf
  apply (Subalgebra.mem_restrictScalars F).mpr
  simpa only [Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring] using
    (semilinearCentralizer.toSubmonoid_le_of_iterate (K := E) (hσ := hσ)
      (τ := RingHom.id E) (hτ := fun _ ↦ rfl) (φ := φ) (ψ := φ.linearIterate hn)
      (funext (φ.linearIterate_apply hn)) hf')

/-- An endomorphism centralizes a linear iterate of a semilinear equivalence exactly when
the corresponding iterate of conjugation fixes it. -/
theorem _root_.LinearEquiv.mem_centralizer_linearIterate_iff_conj_iterate
    {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {σ τ : R →+* R} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : M ≃ₛₗ[σ] M) {n : ℕ} (hn : (σ : R → R)^[n] = id) (f : Module.End R M) :
    f ∈ Subalgebra.centralizer R {e.toLinearMap.linearIterate hn} ↔ e.conj^[n] f = f := by
  have hconj : (e.conjRingEquiv : Module.End R M → Module.End R M) = e.conj :=
    funext e.conjRingEquiv_apply_eq_conj
  rw [← hconj, e.conjRingEquiv_iterate_eq_self_iff,
    Subalgebra.mem_centralizer_iff, Set.forall_mem_singleton]
  simp only [LinearMap.ext_iff, mul_apply_eq_comp, LinearMap.linearIterate_apply]
  exact forall_congr' fun _ ↦ eq_comm

end Iterate

section IterateDimension

variable {F M E V : Type*} [CommRing F] [CommSemiring M] [Field E]
  [Algebra F E] [Algebra M E] [FaithfulSMul M E]
  [AddCommMonoid V] [Module E V] [Module F V] [Module M V]
  [IsScalarTower F E V] [IsScalarTower M E V]

/-- For `φ` with spanning range, if `σ` fixes precisely the image of `F`, then the rank over `F` of
the centralizer of `φ` is at most the rank of the centralizer of the `n`-fold iterate over any
scalar semiring `M` embedded in `E` and fixed by `σ^[n]`. The space can have infinite dimension. -/
theorem rank_semilinearCentralizer_le_rank_semilinearCentralizer_iterate
    {σ τ : E →+* E} (hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E a)
    (hτ : ∀ a : M, τ (algebraMap M E a) = algebraMap M E a)
    {φ : V →ₛₗ[σ] V} {n : ℕ} (hn : (σ : E → E)^[n] = τ)
    (hfix : ∀ x : E, σ x = x → x ∈ (algebraMap F E).range)
    (hφ : Submodule.span E (Set.range φ) = ⊤) :
    Module.rank F (semilinearCentralizer F σ hσ φ) ≤
      Module.rank M (semilinearCentralizer M τ hτ (φ.semilinearIterate hn)) := by
  let := Module.addCommMonoidToAddCommGroup E (M := V)
  let A := semilinearCentralizer F σ hσ φ
  let B := semilinearCentralizer M τ hτ (φ.semilinearIterate hn)
  rw [Module.rank_def F]
  refine ciSup_le' fun s ↦ ?_
  let b : s.val → A := fun i ↦ i.val
  let c : s.val → B := fun i ↦
    ⟨b i, semilinearCentralizer_subset_semilinearCentralizer_iterate hσ hτ φ hn (b i).property⟩
  have hi : LinearIndependent M c := by
    apply LinearIndependent.of_comp B.toSubmodule.subtype
    have hb := linearIndependent_of_semilinearCentralizer (f := b) hfix
      hφ s.property
    exact hb.restrict_scalars' M
  have : Nontrivial M := (algebraMap M E).domain_nontrivial
  exact hi.cardinal_le_rank

end IterateDimension

section ScalarExtension

open Function TensorProduct

variable {F E V : Type*} [CommSemiring F] [Field E] [Algebra F E] [AddCommMonoid V]
  [Module E V] [Module F V] [IsScalarTower F E V]
  {σ : E →+* E} {hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E a} {φ : V →ₛₗ[σ] V}

/-- The scalar-extension map from the semilinear centralizer into endomorphisms is injective
when the semilinear map has spanning range and the scalars map onto the fixed subfield. -/
theorem semilinearCentralizer_liftBaseChange_injective
    (hfix : ∀ a : E, σ a = a → a ∈ Set.range (algebraMap F E))
    (hφ : Submodule.span E (Set.range φ) = ⊤) :
    Function.Injective
      ((semilinearCentralizer F σ hσ φ).toSubmodule.subtype.liftBaseChange E) := by
  let := Module.addCommMonoidToAddCommGroup E (M := V)
  let K := FixedBy.subfield E σ
  let q : F →+* K := (algebraMap F E).codRestrict K hσ
  let : Algebra F K := q.toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq' rfl
  have hK (a : K) : σ ((algebraMap K E) a) = (algebraMap K E) a := by
    -- The algebra map is the subfield inclusion, and the action of σ is evaluation.
    exact (FixedBy.subfield_mem_iff E σ (a : E)).mp a.property
  have : IsScalarTower F K (Module.End E V) := IsScalarTower.of_algebraMap_smul fun a f ↦
    algebraMap_smul E a f
  let D := semilinearCentralizer K _ hK φ
  rw [← semilinearCentralizer_restrictScalars (hσ := hσ) K hK]
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨x, hx⟩ := hfix _ (hK a)
    exact ⟨x, Subtype.ext hx⟩
  apply (LinearMap.injective_liftBaseChange_restrictScalars_iff
    (F := F) (E := E) D.toSubmodule.subtype hq).mpr
  let := Module.addCommMonoidToAddCommGroup K (M := D)
  let b := Module.Free.chooseBasis K D
  apply (LinearMap.liftBaseChange_injective_iff _ b).mpr
  exact linearIndependent_of_semilinearCentralizer (f := b)
    (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
    hφ b.linearIndependent

end ScalarExtension

local notation "iterateCentralizer(" E "," σ "," φ ")" => Subalgebra.centralizer E
  {LinearMap.linearIterate (LinearEquiv.toLinearMap φ) (n := orderOf σ)
    (AlgEquiv.iterate_orderOf_eq_id σ)}

section FiniteOrder

open Function
open scoped TensorProduct

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {F E V : Type*} [CommSemiring F] [Field E] [Algebra F E]
  [AddCommMonoid V] [Module E V]
  (σ : E ≃ₐ[F] E) (φ : V ≃ₛₗ[(σ.toRingEquiv : E →+* E)] V)

local notation "Cφ" => iterateCentralizer(E, σ, φ)

private theorem span_fixed_conj_eq_top (hσ : IsOfFinOrder σ) :
    Submodule.span E {f : Cφ | φ.conj (f : Module.End E V) = f} = ⊤ := by
  have centralizes := φ.mem_centralizer_linearIterate_iff_conj_iterate σ.iterate_orderOf_eq_id
  have hstable (f : Module.End E V) (hf : f ∈ Cφ) : φ.conj f ∈ Cφ := by
    apply (centralizes _).mpr
    rw [← Function.Commute.self_iterate φ.conj (orderOf σ) f,
      (centralizes f).mp hf]
  let ψ := φ.conj.toLinearMap.restrict (p := (Cφ).toSubmodule) (q := (Cφ).toSubmodule) hstable
  have hres : Function.Semiconj Subtype.val ψ φ.conj := fun f ↦
    LinearMap.coe_restrict_apply hstable f
  have hp (f : Cφ) : ψ^[orderOf σ] f = f :=
    Subtype.ext (((hres.iterate_right _) f).trans
      ((centralizes f).mp f.property))
  have hfin : IsOfFinOrder σ.toRingEquiv := orderOf_pos_iff.mp (by
    simpa only [AlgEquiv.orderOf_toRingEquiv] using orderOf_pos_iff.mpr hσ)
  have h := GaloisDescent.span_fixed_eq_top_of_iterate_eq_id σ.toRingEquiv hfin ψ (by
    intro f
    rw [AlgEquiv.orderOf_toRingEquiv]
    exact hp f)
  have fixed_eq : {f : Cφ | φ.conj (f : Module.End E V) = f} = {f : Cφ | ψ f = f} := by
    ext f
    simp only [Set.mem_ofPred_eq, Subtype.ext_iff, hres f]
  rwa [fixed_eq]

variable [Module F V] [IsScalarTower F E V]

local notation "Zφ" => semilinearCentralizer F (σ : E →+* E) σ.commutes φ.toLinearMap

local notation "hιφ" => semilinearCentralizer_le_centralizer_iterate (F := F) σ.commutes
  φ.toLinearMap (σ.iterate_orderOf_eq_id)

local notation "ιφ" => Subalgebra.inclusion hιφ

/-- The scalar extension of the inclusion of semilinear centralizers is bijective when the
coefficient image contains the fixed field and the twist has finite order. -/
theorem bijective_liftEquiv_semilinearCentralizer_inclusion (hσ : IsOfFinOrder σ)
    (hfix : ∀ a : E, σ a = a → a ∈ Set.range (algebraMap F E)) :
    Function.Bijective (AlgHom.liftEquiv F E Zφ Cφ ιφ) := by
  let i : Zφ →ₐ[F] Cφ := ιφ
  rw [← AlgHom.coe_toLinearMap (AlgHom.liftEquiv F E Zφ Cφ i), AlgHom.liftEquiv_toLinearMap]
  constructor
  · have he : (Cφ).toSubmodule.subtype.comp (i.toLinearMap.liftBaseChange E) =
        (Zφ).toSubmodule.subtype.liftBaseChange E := by
      rw [LinearMap.comp_liftBaseChange]
      exact congrArg (LinearMap.liftBaseChange E)
        (congrArg AlgHom.toLinearMap (Subalgebra.val_comp_inclusion _))
    have hi : Injective ((Cφ).toSubmodule.subtype.comp (i.toLinearMap.liftBaseChange E)) := by
      rw [he]
      exact semilinearCentralizer_liftBaseChange_injective (hσ := σ.commutes) hfix
        (by erw [φ.surjective.range_eq, Submodule.span_univ])
    intro x y hxy
    apply hi
    exact congrArg Subtype.val hxy
  · rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange]
    refine eq_top_iff.mpr (span_fixed_conj_eq_top σ φ hσ ▸ Submodule.span_mono ?_)
    intro f hf
    refine ⟨⟨f, mem_semilinearCentralizer_iff_comp.mpr ?_⟩, rfl⟩
    apply (φ.eq_conjRingEquiv_apply_iff (f : Module.End E V)).mp
    rw [φ.conjRingEquiv_apply_eq_conj]
    exact (Set.mem_ofPred.mp hf).symm

/-- For a bijective semilinear map with finite-order twist, scalar extension from any
commutative semiring whose image is the fixed field identifies the semilinear centralizer
with the centralizer of the linear iterate, as algebras over the larger field. -/
noncomputable def semilinearCentralizerBaseChangeEquiv (hσ : IsOfFinOrder σ)
    (hfix : ∀ a : E, σ a = a → a ∈ Set.range (algebraMap F E)) : (E ⊗[F] Zφ) ≃ₐ[E] Cφ :=
  AlgEquiv.ofBijective (AlgHom.liftEquiv F E Zφ Cφ ιφ)
    (bijective_liftEquiv_semilinearCentralizer_inclusion σ φ hσ hfix)

/-- The forward map is the canonical scalar extension of the inclusion of centralizers. -/
theorem semilinearCentralizerBaseChangeEquiv_toAlgHom (hσ : IsOfFinOrder σ)
    (hfix : ∀ a : E, σ a = a → a ∈ Set.range (algebraMap F E)) :
    (semilinearCentralizerBaseChangeEquiv σ φ hσ hfix).toAlgHom =
      AlgHom.liftEquiv F E Zφ Cφ ιφ :=
  AlgEquiv.toAlgHom_ofBijective _ _

/-- The base-change comparison sends a pure tensor to the scaled centralizer element. -/
@[simp↓] theorem semilinearCentralizerBaseChangeEquiv_tmul (hσ : IsOfFinOrder σ)
    (hfix : ∀ a : E, σ a = a → a ∈ Set.range (algebraMap F E)) (a : E) (f : Zφ) :
    semilinearCentralizerBaseChangeEquiv σ φ hσ hfix (a ⊗ₜ[F] f) =
      ⟨a • (f : Module.End E V), (Cφ).smul_mem (hιφ f.property) a⟩ := by
  rw [← AlgEquiv.toAlgHom_apply, semilinearCentralizerBaseChangeEquiv_toAlgHom]
  let i : Zφ →ₐ[F] Cφ := ιφ
  refine (AlgHom.liftEquiv_tmul i a f).trans (Subtype.ext ?_)
  rw [Subalgebra.coe_smul]
  exact congrArg (a • ·) (Subalgebra.coe_inclusion hιφ f)

end FiniteOrder

section Finrank

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommMonoid V] [Module E V] [Module F V] [IsScalarTower F E V]
  (σ : E ≃ₐ[F] E) (φ : V ≃ₛₗ[(σ.toRingEquiv : E →+* E)] V)

/-- The cardinal dimension over the fixed field of the semilinear centralizer equals the dimension
over the ambient field of the centralizer of the order-th iterate (Lawrence–Venkatesh 2.1). -/
theorem rank_semilinearCentralizer_eq_rank_centralizer_iterate (hσ : IsOfFinOrder σ)
    (hfix : ∀ a : E, σ a = a → a ∈ Set.range (algebraMap F E)) :
    Module.rank F (semilinearCentralizer F (σ : E →+* E) σ.commutes φ.toLinearMap) =
      Module.rank E (iterateCentralizer(E, σ, φ)) := by
  let := Module.addCommMonoidToAddCommGroup F
    (M := semilinearCentralizer F (σ : E →+* E) σ.commutes φ.toLinearMap)
  simpa only [Module.rank_baseChange, Cardinal.lift_lift, Cardinal.lift_inj, Cardinal.lift_id] using
    (semilinearCentralizerBaseChangeEquiv σ φ hσ hfix).toLinearEquiv.lift_rank_eq

/-- The dimension over the fixed field of the semilinear centralizer equals the dimension
over the ambient field of the centralizer of the order-th iterate (Lawrence–Venkatesh 2.1). -/
theorem finrank_semilinearCentralizer_eq_finrank_centralizer_iterate (hσ : IsOfFinOrder σ)
    (hfix : ∀ a : E, σ a = a → a ∈ Set.range (algebraMap F E)) :
    Module.finrank F (semilinearCentralizer F (σ : E →+* E) σ.commutes φ.toLinearMap) =
      Module.finrank E (iterateCentralizer(E, σ, φ)) := by
  simp only [Module.finrank, rank_semilinearCentralizer_eq_rank_centralizer_iterate σ φ hσ hfix]

/-- Suppose the `n`-fold scalar iterate is an automorphism `τ` of finite order with fixed
field `F`. For bijective `ψ` the centralizer of `ψ^[n]` over `F` then has the same rank as
the centralizer over `E` of the linear iterate `ψ^[n * orderOf τ]`. -/
theorem rank_semilinearCentralizer_iterate_eq_rank_centralizer_linearIterate
    {ρ : E →+* E} (τ : E ≃ₐ[F] E) (ψ : V →ₛₗ[ρ] V) {n : ℕ} (hn : (ρ : E → E)^[n] = τ)
    (hτ : IsOfFinOrder τ) (hfix : ∀ a : E, τ a = a → a ∈ Set.range (algebraMap F E))
    (hψ : Function.Bijective ψ) :
    Module.rank F (semilinearCentralizer F _ τ.commutes
      (ψ.semilinearIterate (τ := (τ : E →+* E)) hn)) =
    Module.rank E (Subalgebra.centralizer E
      {ψ.linearIterate (n := n * orderOf τ)
        (by rw [Function.iterate_mul, hn, τ.iterate_orderOf_eq_id])}) := by
  -- The ring equivalence supplies the inverse-pair instances for `ofBijective`.
  -- Its coercion to a ring homomorphism agrees definitionally with the algebra equivalence's.
  let u := ψ.semilinearIterate (τ := (τ.toRingEquiv : E →+* E)) hn
  have hu : (u : V → V) = ψ^[n] :=
    ψ.coe_semilinearIterate (τ := (τ.toRingEquiv : E →+* E)) hn
  let e := LinearEquiv.ofBijective u (by rw [hu]; exact hψ.iterate n)
  have hcoe : (e.toLinearMap : V → V) = ψ^[n] := by
    rw [← hu, LinearEquiv.coe_toLinearMap]
    exact funext (LinearEquiv.ofBijective_apply u)
  have he : e.toLinearMap = ψ.semilinearIterate (τ := (τ : E →+* E)) hn :=
    LinearMap.ext fun v ↦ (congrFun hcoe v).trans
      (ψ.semilinearIterate_apply (τ := (τ : E →+* E)) hn v).symm
  have hiter : e.toLinearMap.linearIterate (n := orderOf τ) τ.iterate_orderOf_eq_id =
      ψ.linearIterate (n := n * orderOf τ)
        (by rw [Function.iterate_mul, hn, τ.iterate_orderOf_eq_id]) := by
    refine LinearMap.ext fun v ↦ ?_
    refine (e.toLinearMap.linearIterate_apply (n := orderOf τ) τ.iterate_orderOf_eq_id v).trans ?_
    rw [LinearMap.linearIterate_apply, Function.iterate_mul, hcoe]
  rw [← hiter, ← he]
  exact rank_semilinearCentralizer_eq_rank_centralizer_iterate τ e hτ hfix

end Finrank

end TauCeti
