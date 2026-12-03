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
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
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
Venkatesh: if every element of `E` fixed by `σ` comes from the field `F` and `φ` is surjective,
then `dim_F Z(φ) ≤ (dim_E V)²` (`finrank_semilinearCentralizer_le`). The bound needs neither
finiteness of `E` over `F` nor finiteness of the order of `σ`. Its proof shows that elements of
`Z(φ)` that are linearly independent over `F` stay linearly independent over `E` in
`Module.End E V` (`linearIndependent_of_semilinearCentralizer`).

Suppose the scalar automorphism has finite order `e`, `φ` is bijective, and the image of the
coefficient semiring `F` in `E` is the fixed field. Extending scalars to `E` identifies
`Z(φ)` with the ordinary centralizer of the linear iterate `φᵉ`
(`semilinearCentralizerBaseChangeEquiv`). When `F` is a field, their respective dimensions agree
(`finrank_semilinearCentralizer_eq_finrank_centralizer_iterate`).

For a finite isocrystal `D`, `TauCeti.FiniteIsocrystal.mem_range_endRingHom` describes the same
endomorphisms as the image of the endomorphism ring of `D`.

## Main definitions

* `TauCeti.semilinearCentralizer F σ hσ φ`: the `F`-subalgebra of `Module.End E V` of
  endomorphisms commuting with the `σ`-semilinear map `φ`.

## Main results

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
  Invent. Math. 221 (2020), §2.1, Lemma 2.1.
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
`F` and `φ` is surjective, a family in `Z(φ)` that is linearly independent over `F` is linearly
independent over `E` in `Module.End E V`. -/
theorem linearIndependent_of_semilinearCentralizer
    (hfix : ∀ x : E, σ x = x → x ∈ (algebraMap F E).range) (hφ : Function.Surjective φ)
    {ι : Type*} {f : ι → semilinearCentralizer F σ hσ φ} (hf : LinearIndependent F f) :
    LinearIndependent E fun i ↦ (f i : Module.End E V) :=
  linearIndependent_of_intertwining hfix hφ
    (fun i ↦ mem_semilinearCentralizer_iff.1 (f i).property) <| hf.map'
      (semilinearCentralizer F σ hσ φ).toSubmodule.subtype (Submodule.ker_subtype _)

/-- **Dimension of the semilinear centralizer** (Lawrence–Venkatesh, Lemma 2.1): if every element
of `E` fixed by `σ` comes from `F` and `φ` is surjective, then `dim_F Z(φ) ≤ (dim_E V)²`, as a
bound on the rank. -/
theorem rank_semilinearCentralizer_le [FiniteDimensional E V]
    (hfix : ∀ x : E, σ x = x → x ∈ (algebraMap F E).range) (hφ : Function.Surjective φ) :
    Module.rank F (semilinearCentralizer F σ hσ φ) ≤ (Module.finrank E V ^ 2 : ℕ) := by
  rw [sq, ← Subalgebra.rank_toSubmodule]
  exact rank_le_of_intertwining hfix hφ fun _ ↦ (mem_semilinearCentralizer_iff (hσ := hσ)).1

end Descent

section Dimension

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
  {σ : E →+* E} {hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E a} {φ : V →ₛₗ[σ] V}

/-- The semilinear centralizer is finite-dimensional over `F` when `V` is finite-dimensional over
`E`, every element of `E` fixed by `σ` comes from `F` and `φ` is surjective. -/
theorem finiteDimensional_semilinearCentralizer [FiniteDimensional E V]
    (hfix : ∀ x : E, σ x = x → x ∈ (algebraMap F E).range) (hφ : Function.Surjective φ) :
    FiniteDimensional F (semilinearCentralizer F σ hσ φ) :=
  Module.rank_lt_aleph0_iff.1 <|
    (rank_semilinearCentralizer_le hfix hφ).trans_lt Cardinal.natCast_lt_aleph0

/-- **Dimension of the semilinear centralizer** (Lawrence–Venkatesh, Lemma 2.1): if every element
of `E` fixed by `σ` comes from `F` and `φ` is surjective, then `dim_F Z(φ) ≤ (dim_E V)²`. -/
theorem finrank_semilinearCentralizer_le [FiniteDimensional E V]
    (hfix : ∀ x : E, σ x = x → x ∈ (algebraMap F E).range) (hφ : Function.Surjective φ) :
    Module.finrank F (semilinearCentralizer F σ hσ φ) ≤ Module.finrank E V ^ 2 :=
  Module.finrank_le_of_rank_le (rank_semilinearCentralizer_le hfix hφ)

end Dimension

section Iterate

open Function

variable {F E V : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
  [AddCommMonoid V] [Module E V] [Module F V] [IsScalarTower F E V]

/-- Endomorphisms commuting with a semilinear map commute with each linear iterate. -/
theorem semilinearCentralizer_le_centralizer_iterate {σ : E →+* E}
    (hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E a) (φ : V →ₛₗ[σ] V)
    {n : ℕ} (hn : (σ : E → E)^[n] = id) :
    semilinearCentralizer F σ hσ φ ≤
      (Subalgebra.centralizer E {φ.linearIterate hn}).restrictScalars F := by
  intro f hf
  rw [Subalgebra.mem_restrictScalars, Subalgebra.mem_centralizer_iff, Set.forall_mem_singleton]
  have h : Function.Commute f φ := mem_semilinearCentralizer_iff.mp hf
  apply LinearMap.ext
  intro v
  simpa only [mul_apply_eq_comp, LinearMap.linearIterate_apply] using
    (h.iterate_right n v).symm

end Iterate

section ScalarExtension

open Function TensorProduct

variable {F E V : Type*} [CommSemiring F] [Field E] [Algebra F E] [AddCommMonoid V]
  [Module E V] [Module F V] [IsScalarTower F E V]
  {σ : E →+* E} {hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E a} {φ : V →ₛₗ[σ] V}

/-- The scalar-extension map from the semilinear centralizer into endomorphisms is injective
when the semilinear map is surjective and the coefficient semiring maps onto the fixed subfield. -/
theorem semilinearCentralizer_liftBaseChange_injective
    (hfix : ∀ a : E, σ a = a → a ∈ Set.range (algebraMap F E))
    (hφ : Function.Surjective φ) :
    Function.Injective
      ((semilinearCentralizer F σ hσ φ).toSubmodule.subtype.liftBaseChange E) := by
  let := Module.addCommMonoidToAddCommGroup E (M := V)
  let K := FixedBy.subfield E σ
  let q : F →+* K := (algebraMap F E).codRestrict K hσ
  let : Algebra F K := q.toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq' rfl
  have hK (a : K) : σ ((algebraMap K E) a) = (algebraMap K E) a := a.property
  have : IsScalarTower F K (Module.End E V) := IsScalarTower.of_algebraMap_smul fun a f ↦
    algebraMap_smul E a f
  let D := semilinearCentralizer K _ hK φ
  -- Restriction of scalars keeps the common carrier of commuting endomorphisms.
  let Z := D.restrictScalars F
  have hZ : semilinearCentralizer F σ hσ φ = Z := by
    ext f
    exact mem_semilinearCentralizer_iff.trans
      (mem_semilinearCentralizer_iff (F := K) (hσ := hK)).symm
  rw [hZ]
  let : Module K Z := (inferInstance : Module K D)
  have : IsScalarTower F K Z := IsScalarTower.of_algebraMap_smul fun a f ↦
    Subtype.ext <| algebraMap_smul E a (f : Module.End E V)
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨x, hx⟩ := hfix a a.property
    exact ⟨x, Subtype.ext hx⟩
  have : CompatibleSMul F K E Z := .of_algebraMap_surjective E Z hq
  let e := equivOfCompatibleSMul F K E E Z
  let := Module.addCommMonoidToAddCommGroup K (M := D)
  let b := Module.Free.chooseBasis K D
  have hj : Function.Injective (D.toSubmodule.subtype.liftBaseChange E) := by
    apply (LinearMap.liftBaseChange_injective_iff _ b).mpr
    exact linearIndependent_of_semilinearCentralizer (f := b)
      (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩) hφ b.linearIndependent
  let i := Z.toSubmodule.subtype.liftBaseChange E
  have he : i.comp e.toLinearMap = D.toSubmodule.subtype.liftBaseChange E := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a f
    exact congrArg i (mapOfCompatibleSMul_tmul F K E E Z a f) |>.trans
      (LinearMap.liftBaseChange_tmul ..)
  apply (Function.Injective.of_comp_iff' i e.bijective).mp
  rw [← he] at hj
  intro x y hxy
  exact hj (show i (e x) = i (e y) from hxy)

end ScalarExtension

section FiniteOrder

open Function
open scoped TensorProduct

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {F E V : Type*} [CommSemiring F] [Field E] [Algebra F E]
  [AddCommMonoid V] [Module E V]
  (σ : E ≃ₐ[F] E) (φ : V ≃ₛₗ[(σ.toRingEquiv : E →+* E)] V)

local notation "Cφ" => Subalgebra.centralizer E
  {φ.toLinearMap.linearIterate (n := orderOf σ) (Eq.trans (Eq.symm (AlgEquiv.coe_pow σ _))
      (congrArg DFunLike.coe (pow_orderOf_eq_one σ)))}

private theorem span_fixed_conj_eq_top (hσ : IsOfFinOrder σ) :
    Submodule.span E {f : Cφ | φ.conj (f : Module.End E V) = f} = ⊤ := by
  have hC (f : Module.End E V) : f ∈ Cφ ↔ φ.conj^[orderOf σ] f = f := by
    have he : (φ.conj : Module.End E V → Module.End E V) = φ.conjRingEquiv := rfl
    rw [he, φ.conj_iterate_eq_self_iff, Subalgebra.mem_centralizer_iff, Set.forall_mem_singleton]
    simp only [LinearMap.ext_iff, mul_apply_eq_comp, LinearMap.linearIterate_apply]
    exact forall_congr' fun _ ↦ eq_comm
  have hstable (f : Module.End E V) (hf : f ∈ Cφ) : φ.conj f ∈ Cφ := by
    rw [hC, ← Function.Commute.self_iterate φ.conj (orderOf σ) f, (hC f).mp hf]
  let ψ := φ.conj.toLinearMap.restrict (p := (Cφ).toSubmodule) (q := (Cφ).toSubmodule) hstable
  have hres : Function.Semiconj Subtype.val ψ φ.conj := fun f ↦
    LinearMap.coe_restrict_apply hstable f
  have hp (f : Cφ) : ψ^[orderOf σ] f = f :=
    Subtype.ext (((hres.iterate_right _) f).trans ((hC f).mp f.property))
  have hfin : IsOfFinOrder σ.toRingEquiv := orderOf_pos_iff.mp (by
    simpa only [AlgEquiv.orderOf_toRingEquiv] using orderOf_pos_iff.mpr hσ)
  have h := GaloisDescent.span_fixed_eq_top_of_iterate_eq_id σ.toRingEquiv hfin ψ (by
    intro f
    rw [AlgEquiv.orderOf_toRingEquiv]
    exact hp f)
  convert h using 2
  ext f
  exact (congrArg (· = (f : Module.End E V)) (hres f)).symm.to_iff.trans Subtype.ext_iff.symm

variable [Module F V] [IsScalarTower F E V]

local notation "Zφ" => semilinearCentralizer F (σ : E →+* E) σ.commutes φ.toLinearMap

local notation "ιφ" => Subalgebra.inclusion
  (semilinearCentralizer_le_centralizer_iterate σ.commutes φ.toLinearMap
    (n := orderOf σ) (Eq.trans (Eq.symm (AlgEquiv.coe_pow σ _))
      (congrArg DFunLike.coe (pow_orderOf_eq_one σ))))

/-- For a bijective semilinear map with finite-order twist, scalar extension from any
commutative semiring whose image is the fixed field identifies the semilinear centralizer
with the centralizer of the linear iterate, as algebras over the larger field. -/
noncomputable def semilinearCentralizerBaseChangeEquiv (hσ : IsOfFinOrder σ)
    (hfix : ∀ a : E, σ a = a → a ∈ Set.range (algebraMap F E)) : (E ⊗[F] Zφ) ≃ₐ[E] Cφ := by
  let i : Zφ →ₐ[F] Cφ := ιφ
  apply AlgEquiv.ofBijective (AlgHom.liftEquiv F E Zφ Cφ i)
  have hlift : (AlgHom.liftEquiv F E Zφ Cφ i).toLinearMap = i.toLinearMap.liftBaseChange E := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a f
    exact (AlgHom.liftEquiv_tmul i a f).trans
      (LinearMap.liftBaseChange_tmul E i.toLinearMap a f).symm
  suffices Function.Bijective (i.toLinearMap.liftBaseChange E) by
    simpa only [← hlift, AlgHom.coe_toLinearMap] using this
  constructor
  · have he : (Cφ).toSubmodule.subtype.comp (i.toLinearMap.liftBaseChange E) =
        (Zφ).toSubmodule.subtype.liftBaseChange E := by
      rw [LinearMap.comp_liftBaseChange]
      rfl
    have hi : Injective ((Cφ).toSubmodule.subtype.comp (i.toLinearMap.liftBaseChange E)) := by
      rw [he]
      exact semilinearCentralizer_liftBaseChange_injective (hσ := σ.commutes) hfix φ.surjective
    intro x y hxy
    apply hi
    exact congrArg Subtype.val hxy
  · rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange]
    refine eq_top_iff.mpr (span_fixed_conj_eq_top σ φ hσ ▸ Submodule.span_mono ?_)
    intro f hf
    have h₁ : φ.conj^[1] (f : Module.End E V) = f := by
      simpa only [Set.mem_ofPred_eq, Function.iterate_one] using hf
    exact ⟨⟨f, (φ.conj_iterate_eq_self_iff 1 f).mp h₁⟩, rfl⟩

/-- The forward map is the canonical scalar extension of the inclusion of centralizers. -/
theorem semilinearCentralizerBaseChangeEquiv_toAlgHom (hσ : IsOfFinOrder σ)
    (hfix : ∀ a : E, σ a = a → a ∈ Set.range (algebraMap F E)) :
    (semilinearCentralizerBaseChangeEquiv σ φ hσ hfix).toAlgHom =
      AlgHom.liftEquiv F E Zφ Cφ ιφ := (rfl)

/-- The base-change comparison sends a pure tensor to the scaled centralizer element. -/
@[simp↓] theorem semilinearCentralizerBaseChangeEquiv_tmul (hσ : IsOfFinOrder σ)
    (hfix : ∀ a : E, σ a = a → a ∈ Set.range (algebraMap F E)) (a : E) (f : Zφ) :
    semilinearCentralizerBaseChangeEquiv σ φ hσ hfix (a ⊗ₜ[F] f) =
      a • (show ↥Cφ from ιφ f) := by
  let i : Zφ →ₐ[F] Cφ := ιφ
  exact (congrArg (fun g : E ⊗[F] Zφ →ₐ[E] Cφ ↦ g (a ⊗ₜ[F] f))
    (semilinearCentralizerBaseChangeEquiv_toAlgHom σ φ hσ hfix)).trans
      (AlgHom.liftEquiv_tmul i a f)

@[simp↓] theorem coe_semilinearCentralizerBaseChangeEquiv_tmul (hσ : IsOfFinOrder σ)
    (hfix : ∀ a : E, σ a = a → a ∈ Set.range (algebraMap F E)) (a : E) (f : Zφ) :
    (semilinearCentralizerBaseChangeEquiv σ φ hσ hfix (a ⊗ₜ[F] f) : Module.End E V) =
      a • (f : Module.End E V) := congrArg Subtype.val
        (semilinearCentralizerBaseChangeEquiv_tmul σ φ hσ hfix a f)

@[simp↓] theorem semilinearCentralizerBaseChangeEquiv_tmul_apply (hσ : IsOfFinOrder σ)
    (hfix : ∀ a : E, σ a = a → a ∈ Set.range (algebraMap F E)) (a : E) (f : Zφ) (v : V) :
    (semilinearCentralizerBaseChangeEquiv σ φ hσ hfix (a ⊗ₜ[F] f) : Module.End E V) v =
      a • (f : Module.End E V) v :=
  congrArg (fun g : Module.End E V ↦ g v) (coe_semilinearCentralizerBaseChangeEquiv_tmul
    σ φ hσ hfix a f)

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
      Module.rank E (Subalgebra.centralizer E
        {φ.toLinearMap.linearIterate (n := orderOf σ) (Eq.trans (Eq.symm (AlgEquiv.coe_pow σ _))
      (congrArg DFunLike.coe (pow_orderOf_eq_one σ)))}) := by
  let := Module.addCommMonoidToAddCommGroup F
    (M := semilinearCentralizer F (σ : E →+* E) σ.commutes φ.toLinearMap)
  simpa [Module.rank_baseChange] using
    (semilinearCentralizerBaseChangeEquiv σ φ hσ hfix).toLinearEquiv.lift_rank_eq

/-- The dimension over the fixed field of the semilinear centralizer equals the dimension
over the ambient field of the centralizer of the order-th iterate (Lawrence–Venkatesh 2.1). -/
theorem finrank_semilinearCentralizer_eq_finrank_centralizer_iterate (hσ : IsOfFinOrder σ)
    (hfix : ∀ a : E, σ a = a → a ∈ Set.range (algebraMap F E)) :
    Module.finrank F (semilinearCentralizer F (σ : E →+* E) σ.commutes φ.toLinearMap) =
      Module.finrank E (Subalgebra.centralizer E
        {φ.toLinearMap.linearIterate (n := orderOf σ) (Eq.trans (Eq.symm (AlgEquiv.coe_pow σ _))
      (congrArg DFunLike.coe (pow_orderOf_eq_one σ)))}) := by
  exact congrArg Cardinal.toNat (rank_semilinearCentralizer_eq_rank_centralizer_iterate
    σ φ hσ hfix)

end Finrank

end TauCeti
