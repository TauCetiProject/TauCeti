/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.LinearAlgebra.RootSystem.Basic
import TauCeti.LinearAlgebra.Basis.IntegralCharacter
import TauCeti.LinearAlgebra.RootSystem.EquivComp

/-!
# Bases of root pairings

This file records basic properties of `RootPairing.Base` that depend only on the definition of a
base in Mathlib and `RootPairing.corootKer`, and how bases are transported along equivalences and
automorphisms of root pairings.

## Main definitions

* `RootPairing.Base.simpleCorootEval`: the values of a weight on the simple coroots.
* `RootPairing.Base.supportPerm` is the permutation of `b.support` induced by an automorphism
  stabilizing `b.support`.
* `RootPairing.Hom.supportEquiv` is the bijection of simple roots induced by a homomorphism of root
  pairings which maps the simple roots of one base to simple roots of another.

## Main results

* `RootPairing.Base.ext`: a base is determined by its support, the indices of its simple roots.
* `RootPairing.coroot'_eq_zero_of_forall_mem_support`: a weight killed by the simple coroots is
  killed by every coroot.
* `RootPairing.Base.iInf_ker_coroot'_support_eq_corootKer`: the common kernel of the simple coroot
  functionals equals `P.corootKer`.
* `RootPairing.Base.simpleCorootEval_injective_iff`: a weight is determined by its values on the
  simple coroots exactly when no nonzero weight is killed by every coroot.
* `RootPairing.Base.existsUnique_monoidHom_apply_ofAdd_root`: when the coefficient ring has
  characteristic zero and the roots span the lattice, a homomorphism out of it is freely determined
  by its values on the simple roots.
* `RootPairing.Base.map_id` and `RootPairing.Base.map_comp`: transport of bases along equivalences
  is functorial.
* `RootPairing.Base.map_symm_map` and `RootPairing.Base.map_map_symm`: transport along an
  equivalence and transport along its inverse undo each other.
* `RootPairing.Base.map_one` and `RootPairing.Base.map_mul`: transporting bases is an action of the
  automorphism group. `RootPairing.Base.map_eq_of_forall_mem_support` says an automorphism
  permuting the simple roots fixes the base, and `RootPairing.Base.mem_support_indexEquiv_iff` says
  it preserves simple-root membership in both directions.
* `RootPairing.Base.map_eq_of_indexEquiv_apply`: an equivalence of root pairings that matches the
  simple roots of two bases carries one base to the other.
* `RootPairing.Hom.mem_support_indexEquiv_iff`: a homomorphism of root pairings that maps simple
  roots to simple roots maps no other root to a simple root.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **A base is determined by its simple roots.** The other fields of a base are propositions about
its support. -/
@[ext]
theorem Base.ext {P : RootPairing ι R M N} {b b' : P.Base} (h : b.support = b'.support) :
    b = b' := by
  cases b
  cases b'
  subst h
  rfl

/-- A root pairing with finitely many roots has only finitely many bases. -/
instance {P : RootPairing ι R M N} [Finite ι] : Finite P.Base :=
  Finite.of_injective Base.support fun _ _ ↦ Base.ext

/-- **A weight killed by the simple coroots is killed by every coroot**, since every coroot is an
integer combination of the simple coroots. -/
theorem coroot'_eq_zero_of_forall_mem_support (P : RootPairing ι R M N) (b : P.Base) {x : M}
    (hx : ∀ i ∈ b.support, P.coroot' i x = 0) (j : ι) : P.coroot' j x = 0 :=
  LinearMap.eqOn_span (R := ℤ) (f := (P.toLinearMap x).toAddMonoidHom.toIntLinearMap) (g := 0)
    (by rintro _ ⟨i, hi, rfl⟩; exact hx i hi) (b.coroot_mem_span_int j)

/-- For any base `b`, the common kernel of the *simple* coroot functionals equals `P.corootKer`. -/
theorem Base.iInf_ker_coroot'_support_eq_corootKer {P : RootPairing ι R M N} (b : P.Base) :
    (⨅ i ∈ b.support, LinearMap.ker (P.coroot' i)) = P.corootKer := by
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, RootPairing.mem_corootKer]
  exact ⟨fun hx ↦ P.coroot'_eq_zero_of_forall_mem_support b hx, fun hx i _ ↦ hx i⟩

namespace Base

variable {P : RootPairing ι R M N}

/-! ### The values of a weight on the simple coroots -/

/-- The values of a weight on the simple coroots, as a linear map. For a semisimple root datum it
embeds the weights in the lattice spanned by the fundamental weights. -/
def simpleCorootEval (b : P.Base) : M →ₗ[R] b.support → R :=
  LinearMap.pi fun i ↦ P.coroot' i

/-- The coordinate of a weight at a simple root is its value on the simple coroot. -/
@[simp]
theorem simpleCorootEval_apply (b : P.Base) (x : M) (i : b.support) :
    b.simpleCorootEval x i = P.coroot' i x := by
  rw [simpleCorootEval, LinearMap.pi_apply]

/-- The weights on which every simple coroot vanishes are those on which every coroot does. -/
@[simp]
theorem ker_simpleCorootEval (b : P.Base) : LinearMap.ker b.simpleCorootEval = P.corootKer := by
  rw [← b.iInf_ker_coroot'_support_eq_corootKer, simpleCorootEval, LinearMap.ker_pi, iInf_subtype]

/-- A weight is determined by its values on the simple coroots exactly when no nonzero weight is
killed by every coroot. -/
theorem simpleCorootEval_injective_iff (b : P.Base) :
    Function.Injective b.simpleCorootEval ↔ P.corootKer = ⊥ := by
  rw [← LinearMap.ker_eq_bot, ker_simpleCorootEval]

/-! ### Transport along equivalences and automorphisms -/

/-- Transporting a base along a composite of equivalences transports it along each factor in
turn. -/
protected theorem map_comp {ι₂ M₂ N₂ ι₃ M₃ N₃ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃] [Module R N₃]
    {Q : RootPairing ι₂ R M₂ N₂} {S : RootPairing ι₃ R M₃ N₃} (b : P.Base) (f : Q.Equiv S)
    (e : P.Equiv Q) : b.map (RootPairing.Equiv.comp f e) = (b.map e).map f := by
  classical
  ext i
  simp [Finset.image_image]

/-- Transporting a base along the identity equivalence does nothing. -/
@[simp]
protected theorem map_id (b : P.Base) : b.map (RootPairing.Equiv.id P) = b := by
  classical
  ext i
  simp

/-- Transporting a base along an equivalence and then along its inverse returns the base. -/
@[simp]
theorem map_symm_map {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂]
    [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂} (b : P.Base) (e : P.Equiv Q) :
    (b.map e).map (RootPairing.Equiv.symm P Q e) = b := by
  rw [← Base.map_comp, Equiv.symm_comp_self, Base.map_id]

/-- Transporting a base along the inverse of an equivalence and then along the equivalence returns
the base. -/
@[simp]
theorem map_map_symm {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂]
    [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂} (c : Q.Base) (e : P.Equiv Q) :
    (c.map (RootPairing.Equiv.symm P Q e)).map e = c := by
  rw [← Base.map_comp, Equiv.self_comp_symm, Base.map_id]

/-- Transporting a base along the identity automorphism does nothing. -/
@[simp]
protected theorem map_one (b : P.Base) : b.map (1 : P.Aut) = b := by
  rw [Equiv.one_eq_id, Base.map_id]

/-- Transporting a base along a product of automorphisms transports it along each factor in turn,
the right-hand factor first. -/
protected theorem map_mul (b : P.Base) (g h : P.Aut) : b.map (g * h) = (b.map h).map g := by
  rw [Equiv.mul_eq_comp, Base.map_comp]

/-- An automorphism acting on a numbering of the simple roots through a map of the labels, for
instance reversal of a chain, preserves the support. -/
theorem indexEquiv_mem_support_of_apply_eq {b : P.Base} {σ : P.Aut}
    {κ : Type*} {d : κ ≃ b.support} {π : κ → κ}
    (hπ : ∀ i, σ.indexEquiv (d i) = d (π i)) (j : ι) (hj : j ∈ b.support) :
    σ.indexEquiv j ∈ b.support := by
  obtain ⟨i, hi⟩ := d.surjective ⟨j, hj⟩
  have hij : (d i : ι) = j := congrArg Subtype.val hi
  rw [← hij, hπ]
  exact (d (π i)).property

/-- An equivalence of root pairings that restricts to a bijection from the simple roots of `b` to
those of `c` carries `b` to `c`. -/
theorem map_eq_of_indexEquiv_apply {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂} {b : P.Base} {c : Q.Base}
    {e : P.Equiv Q} (σ : b.support ≃ c.support) (h : ∀ i : b.support, e.indexEquiv i = σ i) :
    b.map e = c := by
  classical
  refine ext ?_
  rw [support_map_eq]
  ext j
  rw [Finset.mem_image]
  refine ⟨?_, fun hj ↦ ⟨σ.symm ⟨j, hj⟩, (σ.symm ⟨j, hj⟩).property, by simp [h]⟩⟩
  rintro ⟨i, hi, rfl⟩
  rw [h ⟨i, hi⟩]
  exact (σ ⟨i, hi⟩).property

/-- An automorphism carrying every simple root of `b` to a simple root fixes `b`. -/
theorem map_eq_of_forall_mem_support {b : P.Base} {u : P.Aut}
    (hu : ∀ j ∈ b.support, u.indexEquiv j ∈ b.support) : b.map u = b := by
  classical
  exact ext <| Finset.eq_of_subset_of_card_le (by simpa [Finset.image_subset_iff] using hu)
    (by rw [support_map_eq, Finset.card_image_of_injective _ u.indexEquiv.injective])

/-- An automorphism carrying `b.support` into itself maps a root index into `b.support` if and only
if the index already lies in `b.support`, because `b.support` is finite. -/
theorem mem_support_indexEquiv_iff (b : P.Base) {u : P.Aut}
    (hu : ∀ j ∈ b.support, u.indexEquiv j ∈ b.support) (i : ι) :
    u.indexEquiv i ∈ b.support ↔ i ∈ b.support := by
  classical
  -- `b.support` is the image of itself under `u`, since `u` fixes `b`.
  conv_lhs => rw [← map_eq_of_forall_mem_support hu, support_map_eq]
  exact u.indexEquiv.injective.mem_finset_image

/-- The permutation of `b.support` induced by an automorphism stabilizing `b.support`. -/
noncomputable def supportPerm (b : P.Base) {σ : P.Aut}
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) : Equiv.Perm b.support :=
  Equiv.Perm.subtypePerm σ.indexEquiv (b.mem_support_indexEquiv_iff hσ)

/-- The permutation `b.supportPerm hσ` acts on a simple root index as `σ` does. -/
@[simp] theorem coe_supportPerm_apply (b : P.Base) {σ : P.Aut}
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) (i : b.support) :
    (b.supportPerm hσ i : ι) = σ.indexEquiv i := by simp [supportPerm]

/-- The inverse of `b.supportPerm hσ` acts on a simple root index as `σ⁻¹` does. -/
@[simp] theorem coe_supportPerm_symm_apply (b : P.Base) {σ : P.Aut}
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) (i : b.support) :
    ((b.supportPerm hσ).symm i : ι) = σ.indexEquiv.symm i := by rfl

/-- Two simple root indices lie in the same cycle of `b.supportPerm hσ` exactly when they lie in
the same cycle of `σ`. -/
@[simp] theorem sameCycle_supportPerm_iff (b : P.Base) {σ : P.Aut}
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {i j : b.support} :
    Equiv.Perm.SameCycle (b.supportPerm hσ) i j ↔
      Equiv.Perm.SameCycle σ.indexEquiv (i : ι) (j : ι) :=
  exists_congr fun k ↦ by
    rw [← Subtype.coe_inj, supportPerm, Equiv.Perm.subtypePerm_zpow, Equiv.Perm.subtypePerm_apply]

end Base

namespace Hom

variable [Nontrivial R] {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂]
  [Module R N₂] {P : RootPairing ι R M N} {P₂ : RootPairing ι₂ R M₂ N₂} (f : P.Hom P₂) {b : P.Base}
  {b₂ : P₂.Base} (hf : ∀ i ∈ b.support, f.indexEquiv i ∈ b₂.support)

include hf in
/-- A homomorphism of root pairings that maps the simple roots of `b` to simple roots of `b₂` maps a
root to a simple root only if the root is simple: the image of every root is a combination of the
images of the simple roots, and the simple roots of `b₂` are linearly independent. -/
theorem mem_support_indexEquiv_iff (i : ι) : f.indexEquiv i ∈ b₂.support ↔ i ∈ b.support := by
  refine ⟨fun hi ↦ by_contra fun hi' ↦ ?_, hf i⟩
  have hspan : P.root i ∈ Submodule.span R (P.root '' b.support) := by
    rw [b.span_root_support]
    exact Submodule.subset_span (Set.mem_range_self i)
  refine (b₂.linearIndepOn_root.mono (t := insert (f.indexEquiv i) (f.indexEquiv '' b.support))
    ?_).notMem_span_of_insert (by simpa using hi') ?_
  · exact Set.insert_subset hi (Set.image_subset_iff.mpr hf)
  · have h := Submodule.mem_map_of_mem (f := f.weightMap) hspan
    rw [Submodule.map_span, ← Set.image_comp, f.root_weightMap, Set.image_comp] at h
    rwa [← f.root_weightMap_apply]

/-- The bijection of simple roots given by a homomorphism of root pairings which maps the simple
roots of one base to simple roots of another. -/
def supportEquiv : b.support ≃ b₂.support :=
  f.indexEquiv.subtypeEquiv fun i ↦ (f.mem_support_indexEquiv_iff hf i).symm

/-- The bijection of simple roots acts on indices as the index bijection. -/
@[simp]
theorem coe_supportEquiv_apply (i : b.support) : (f.supportEquiv hf i : ι₂) = f.indexEquiv i := by
  simp [supportEquiv]

/-- The inverse of the bijection of simple roots acts on indices as the inverse of the index
bijection. -/
@[simp]
theorem coe_supportEquiv_symm_apply (j : b₂.support) :
    ((f.supportEquiv hf).symm j : ι) = f.indexEquiv.symm j := by
  simp [supportEquiv]

end Hom

/-- **Characters of the root lattice are prescribed freely on the simple roots.** Let `P` be a
root pairing with a base over a ring of characteristic zero. If the roots span the lattice `M` over
`ℤ`, then a homomorphism from `M` to a commutative group is determined by its values on the simple
roots, and these values can be arbitrary. -/
theorem Base.existsUnique_monoidHom_apply_ofAdd_root {ι R M N G : Type*} [CommRing R]
    [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [CommGroup G] {P : RootPairing ι R M N} (b : P.Base) (hspan : P.rootSpan ℤ = ⊤)
    (ψ : b.support → G) :
    ∃! χ : Multiplicative M →* G, ∀ i : b.support, χ (Multiplicative.ofAdd (P.root i)) = ψ i := by
  let B := b.toWeightBasisInt.map (LinearEquiv.ofTop _ hspan)
  have hB (i : b.support) : B i = P.root i := by simp [B]
  simpa only [funext_iff, B.charEquiv_apply, hB] using (B.charEquiv G).bijective.existsUnique ψ

end RootPairing
