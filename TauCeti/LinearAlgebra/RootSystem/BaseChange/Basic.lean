/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.Basic
-- `Function.Injective.isDomain`, pulling `IsDomain` back along an injective algebra map.
import Mathlib.Algebra.Ring.Hom.InjSurj
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Extension of scalars of a root pairing

Let `P` be a root pairing over a commutative ring `R`, with weight space `M` and coweight space
`N`, and let `S` be an `R`-algebra. This file constructs its extension of scalars
`P.baseChange S`, a root pairing over `S` on `S ⊗[R] M` and `S ⊗[R] N`. The roots and coroots are
`1 ⊗ α` and `1 ⊗ α∨`, the reflection permutations are unchanged, and the pairing is the
`S`-bilinear extension `LinearMap.baseChangePairing` of the pairing of `P`.

Two hypotheses make this a root pairing. The coweight space `N` is finite and free, so that the
extended pairing is again perfect; and `algebraMap R S` is injective (`[FaithfulSMul R S]`), so that
distinct roots stay distinct. The main instance is a root datum, a root pairing over `ℤ` on
finitely generated lattices `X` and `Y`, whose rational scalar extension
`P.baseChange ℚ` on `ℚ ⊗[ℤ] X` and `ℚ ⊗[ℤ] Y` is the root pairing over `ℚ` that the datum
determines. Unlike the integral root datum, this rational pairing can be a root system even when
the roots do not span `X` over `ℤ`.

The properties that pass to the extension are recorded here: the pairing values (hence being
crystallographic and the integral Cartan integers), linear independence of two roots and
reducedness (for flat `S`, or for finitely many roots and a domain `S` of characteristic zero), and
spanning, via
the identification of the root span of the extension with the base change of the root span.
Irreducibility is not transported. `RootPairing.IsIrreducible` asks every nonzero
reflection-invariant submodule to be the whole module, which fails over `ℤ` for any nonzero lattice
`X`, since `2 • X` is invariant; so irreducibility of the rational extension has to be established
over `ℚ` itself.

For the special case of the standard lattices `κ → R` paired by the dot product, where the extension
can be written on `κ → S` without tensor products, see
`TauCeti/LinearAlgebra/RootSystem/BaseChange/Pi.lean`.

## Main definitions

* `RootPairing.baseChange`: the extension of scalars of a root pairing along an `R`-algebra `S`.

## Main results

* `RootPairing.tensorProduct_mk_injective`: for a faithful algebra `S`, the map `m ↦ 1 ⊗ m` on the
  weight module is injective.
* `RootPairing.baseChange_pairing`, `RootPairing.baseChange_coroot'_tmul`, and
  `RootPairing.baseChange_root'_tmul`: the pairings and root/coroot forms of the extension on pure
  tensors.
* `RootPairing.toLinearMap_flip_baseChange_apply`, `RootPairing.root'_flip_baseChange` and
  `RootPairing.flip_baseChange_coroot'`: extension of scalars is compatible with exchanging roots
  and coroots.
* `RootPairing.baseChange_reflection_tmul` and `RootPairing.baseChange_coreflection_tmul`: the
  reflections of the extension are the extensions of the reflections of `P`.
  `RootPairing.range_reflection_baseChange_subset`: an inclusion between the sets of reflections of
  two root pairings on the same spaces is kept.
* `RootPairing.tmul_mem_corootKer_flip_baseChange`: if every root kills a coweight `z`, every root
  of the extension kills `a ⊗ z`.
* `RootPairing.tmul_coroot_reflectionPerm` and `RootPairing.root'_reflectionPerm_baseChange_apply`:
  the scalar-extended coroots and roots are permuted by the scalar-extended coreflections, for any
  `R`-algebra `S` and any coweight space.
* `RootPairing.root'_baseChange_reflectionPerm_self`: reflecting a root in itself negates its root
  functional on the extension.
* `RootPairing.isValuedIn_baseChange` and `RootPairing.baseChange_pairingIn`: the extension of a
  pairing valued in `T` is valued in `T`, with the same values; in particular extension of scalars
  preserves being crystallographic.
* `RootPairing.baseChange_coxeterWeight`: the Coxeter weights of the extension are the images of
  those of `P`.
* `RootPairing.isReduced_baseChange`: extension along a flat algebra preserves reducedness.
* `RootPairing.linearIndependent_pair_root_baseChange_iff` and
  `RootPairing.isReduced_baseChange_of_charZero`: for finitely many roots and a domain `S` of
  characteristic zero, extension of scalars preserves and reflects linear independence of two
  roots, and preserves reducedness, with no flatness hypothesis.
* `RootPairing.rootSpan_baseChange` and `RootPairing.corootSpan_baseChange`: the root and coroot
  spans of the extension are the extensions of the root and coroot spans.
* `RootPairing.mem_rootSpan_baseChange_iff`: the `R`-span of the roots of the extension is the image
  of the `R`-span of the roots.
* `RootPairing.ker_baseChange_mkQ_rootSpan`: the quotient by the root span commutes with extension
  of scalars.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

open Module TensorProduct Function Set
open Submodule (span)

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- For a faithful `R`-algebra `S`, the canonical map `m ↦ 1 ⊗ m` on the weight module of a root
pairing is injective. -/
theorem tensorProduct_mk_injective (P : RootPairing ι R M N) (S : Type*) [CommSemiring S]
    [Algebra R S] [FaithfulSMul R S] : Function.Injective (TensorProduct.mk R S M 1) :=
  P.toLinearMap.tensorProduct_mk_injective_of_injective S
    (LinearMap.IsPerfPair.bijective_left _).injective

section Reflection

variable (P : RootPairing ι R M N) (S : Type*) [CommRing S] [Algebra R S]

/-- The scalar-extended coroots are permuted by the scalar-extended coreflections. This holds for
every `R`-algebra `S`, including those over which `P` has no extension of scalars as a root
pairing. -/
theorem tmul_coroot_reflectionPerm (i j : ι) (a : S) :
    a ⊗ₜ[R] P.coroot (P.reflectionPerm i j) = a ⊗ₜ[R] P.coroot j -
      (P.root' i).baseChange S (a ⊗ₜ[R] P.coroot j) • (1 : S) ⊗ₜ[R] P.coroot i := by
  simp [coroot_reflectionPerm, coreflection_apply, tmul_sub, smul_tmul']

/-- The scalar-extended roots are permuted by the scalar-extended coreflections. This holds for
every `R`-algebra `S`, including those over which `P` has no extension of scalars as a root
pairing. -/
theorem root'_reflectionPerm_baseChange_apply (i j : ι) (y : S ⊗[R] N) :
    (P.root' (P.reflectionPerm i j)).baseChange S y =
      (P.root' j).baseChange S
        (y - (P.root' i).baseChange S y • (1 : S) ⊗ₜ[R] P.coroot i) := by
  induction y using TensorProduct.inductionOn with
  | tmul a y =>
    simp [root', root_reflectionPerm, reflection_apply, Algebra.smul_def]
    ring
  | add y z hy hz =>
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at hy hz ⊢
    rw [hy, hz]
    ring

end Reflection

variable (P : RootPairing ι R M N) (S : Type*) [CommRing S] [Algebra R S] [FaithfulSMul R S]
  [Free R N] [Module.Finite R N]

/-- **Extension of scalars of a root pairing.** For an `R`-algebra `S` with `algebraMap R S`
injective, and a finite free coweight space, the root pairing `P` extends to a root pairing over `S`
on `S ⊗[R] M` and `S ⊗[R] N`, with roots `1 ⊗ α`, coroots `1 ⊗ α∨`, the same reflection
permutations, and the `S`-bilinear extension of the pairing of `P`. -/
noncomputable def baseChange : RootPairing ι S (S ⊗[R] M) (S ⊗[R] N) where
  toLinearMap := P.toLinearMap.baseChangePairing S
  root := ⟨TensorProduct.mk R S M 1 ∘ P.root,
    (P.tensorProduct_mk_injective S).comp P.root.injective⟩
  coroot := ⟨TensorProduct.mk R S N 1 ∘ P.coroot,
    (P.flip.tensorProduct_mk_injective S).comp P.coroot.injective⟩
  root_coroot_two i := by simp [P.root_coroot_two, map_ofNat]
  reflectionPerm := P.reflectionPerm
  reflectionPerm_root i j := by
    simp [← P.reflectionPerm_root, tmul_sub, algebraMap_smul]
  reflectionPerm_coroot i j := by
    simp [← P.reflectionPerm_coroot, tmul_sub, algebraMap_smul]

@[simp]
theorem baseChange_toLinearMap :
    (P.baseChange S).toLinearMap = P.toLinearMap.baseChangePairing S :=
  (rfl)

@[simp]
theorem baseChange_root (i : ι) : (P.baseChange S).root i = 1 ⊗ₜ P.root i :=
  (rfl)

@[simp]
theorem baseChange_coroot (i : ι) : (P.baseChange S).coroot i = 1 ⊗ₜ P.coroot i :=
  (rfl)

/-- An original weight belongs to the additive cone of a family of roots exactly when its
image belongs to the corresponding cone after extension of scalars. -/
theorem mem_closure_root_baseChange_iff {s : Set ι} {x : M} :
    (1 : S) ⊗ₜ[R] x ∈ AddSubmonoid.closure ((P.baseChange S).root '' s) ↔
      x ∈ AddSubmonoid.closure (P.root '' s) := by
  have himage : (TensorProduct.mk R S M 1).toAddMonoidHom '' (P.root '' s) =
      (P.baseChange S).root '' s := by
    simp only [image_image, baseChange_root, LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply]
  rw [← himage, ← AddMonoidHom.map_mclosure]
  exact AddSubmonoid.mem_map_iff_mem (P.tensorProduct_mk_injective S)

/-- The analogous comparison of additive cones for coroots. -/
theorem mem_closure_coroot_baseChange_iff {s : Set ι} {y : N} :
    (1 : S) ⊗ₜ[R] y ∈ AddSubmonoid.closure ((P.baseChange S).coroot '' s) ↔
      y ∈ AddSubmonoid.closure (P.coroot '' s) := by
  have himage : (TensorProduct.mk R S N 1).toAddMonoidHom '' (P.coroot '' s) =
      (P.baseChange S).coroot '' s := by
    simp only [image_image, baseChange_coroot, LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply]
  rw [← himage, ← AddMonoidHom.map_mclosure]
  exact AddSubmonoid.mem_map_iff_mem (P.flip.tensorProduct_mk_injective S)

@[simp]
theorem baseChange_reflectionPerm : (P.baseChange S).reflectionPerm = P.reflectionPerm :=
  (rfl)

/-- Reflecting a root of `P` in itself negates its root functional on the extended coweight
space. -/
@[simp]
theorem root'_baseChange_reflectionPerm_self (i : ι) :
    (P.baseChange S).root' (P.reflectionPerm i i) = -(P.baseChange S).root' i := by
  rw [root', ← P.baseChange_reflectionPerm S, root_reflectionPerm, reflection_apply_self, map_neg]

@[simp]
theorem baseChange_pairing (i j : ι) :
    (P.baseChange S).pairing i j = algebraMap R S (P.pairing i j) := by
  rw [← root_coroot_eq_pairing, ← root_coroot_eq_pairing]
  simp only [baseChange_toLinearMap, baseChange_root, baseChange_coroot,
    LinearMap.baseChangePairing_tmul_tmul, one_mul]

/-- Injective extension of scalars preserves and reflects orthogonality of roots. -/
@[simp]
theorem isOrthogonal_baseChange_iff (i j : ι) :
    (P.baseChange S).IsOrthogonal i j ↔ P.IsOrthogonal i j := by
  simp only [IsOrthogonal, baseChange_pairing,
    map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R S)]

-- Not `@[simp]`: `coroot'` is `abbrev` for `toLinearMap.flip ∘ coroot`, so `LinearMap.flip_apply`
-- and `LinearMap.baseChangePairing_tmul_tmul` already simplify the left-hand side (`simpNF`).
theorem baseChange_coroot'_tmul (i : ι) (a : S) (x : M) :
    (P.baseChange S).coroot' i (a ⊗ₜ x) = a * algebraMap R S (P.coroot' i x) := by
  simp

@[simp]
theorem baseChange_root'_tmul (i : ι) (a : S) (y : N) :
    (P.baseChange S).root' i (a ⊗ₜ y) = a * algebraMap R S (P.root' i y) := by
  simp [root']

section Flip

variable [Free R M] [Module.Finite R M]

-- Not `@[simp]`: `simp` already rewrites the pairings of both extensions with
-- `baseChange_toLinearMap`.
/-- The pairing of the extension of `P.flip` is that of the extension of `P`, with the arguments
exchanged. -/
theorem toLinearMap_flip_baseChange_apply (m : S ⊗[R] M) (n : S ⊗[R] N) :
    (P.flip.baseChange S).toLinearMap n m = (P.baseChange S).toLinearMap m n := by
  simpa using (LinearMap.congr_fun₂ (P.toLinearMap.flip_baseChangePairing S) n m).symm

/-- The roots of the extension of `P.flip` are the coroots of the extension of `P`, as linear
forms. -/
@[simp]
theorem root'_flip_baseChange (i : ι) :
    (P.flip.baseChange S).root' i = (P.baseChange S).coroot' i := by
  ext
  simp [root']

/-- The coroots of the extension of `P.flip` are the roots of the extension of `P`, as linear
forms. -/
@[simp]
theorem flip_baseChange_coroot' (i : ι) :
    (P.flip.baseChange S).coroot' i = (P.baseChange S).root' i := by
  ext
  simp [root']

end Flip

/-- The Coxeter weights of the extension are those of `P`, mapped to `S`. -/
@[simp]
theorem baseChange_coxeterWeight (i j : ι) :
    (P.baseChange S).coxeterWeight i j = algebraMap R S (P.coxeterWeight i j) := by
  simp [coxeterWeight]

/-- The reflections of the extension are the extensions of the reflections of `P`. -/
@[simp]
theorem baseChange_reflection_tmul (i : ι) (a : S) (x : M) :
    (P.baseChange S).reflection i (a ⊗ₜ x) = a ⊗ₜ P.reflection i x := by
  simp [reflection_apply, tmul_sub, smul_tmul', Algebra.smul_def, mul_comm]

/-- The coreflections of the extension are the extensions of the coreflections of `P`. -/
@[simp]
theorem baseChange_coreflection_tmul (i : ι) (a : S) (y : N) :
    (P.baseChange S).coreflection i (a ⊗ₜ y) = a ⊗ₜ P.coreflection i y := by
  simp [coreflection_apply, tmul_sub, smul_tmul', Algebra.smul_def, mul_comm]

variable {P} in
/-- **Extension of scalars keeps inclusions between sets of reflections**: if every reflection of
the root pairing `Q` is a reflection of `P`, the same holds for the extensions. -/
theorem range_reflection_baseChange_subset {κ : Type*} {Q : RootPairing κ R M N}
    (h : range Q.reflection ⊆ range P.reflection) :
    range (Q.baseChange S).reflection ⊆ range (P.baseChange S).reflection := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := h ⟨i, rfl⟩
  refine ⟨j, LinearEquiv.toLinearMap_injective <| AlgebraTensorModule.ext fun a x ↦ ?_⟩
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, baseChange_reflection_tmul,
    baseChange_reflection_tmul, hj]

variable {P} in
/-- **Extension of scalars keeps a coweight killed by every root**: if every root kills `z`, every
root of `P.baseChange S` kills `a ⊗ z`. -/
theorem tmul_mem_corootKer_flip_baseChange {z : N} (hz : z ∈ P.flip.corootKer) (a : S) :
    a ⊗ₜ z ∈ (P.baseChange S).flip.corootKer := by
  refine mem_corootKer.mpr fun i ↦ ?_
  have h := mem_corootKer.mp hz i
  simp only [coroot', flip_toLinearMap, LinearMap.flip_flip, flip_coroot] at h ⊢
  rw [← root', baseChange_root'_tmul, root', h, map_zero, mul_zero]

section IsValuedIn

variable (T : Type*) [CommRing T] [Algebra T R] [Algebra T S] [IsScalarTower T R S]

/-- The extension of a root pairing valued in `T` is valued in `T`. In particular, extension of
scalars preserves being crystallographic. -/
instance isValuedIn_baseChange [P.IsValuedIn T] : (P.baseChange S).IsValuedIn T where
  exists_value i j := by
    obtain ⟨t, ht⟩ := P.exists_value (S := T) i j
    exact ⟨t, by simp [IsScalarTower.algebraMap_apply T R S, ht]⟩

/-- The `T`-valued pairings of the extension are those of `P`; for `T = ℤ` these are the
Cartan integers. -/
@[simp]
theorem baseChange_pairingIn [P.IsValuedIn T] (i j : ι) :
    (P.baseChange S).pairingIn T i j = P.pairingIn T i j := by
  -- Without injectivity of the maps from T, the chosen preimage need not be unique.
  -- Unfold pairingIn to compare the predicates from which it chooses; injectivity of
  -- R → S identifies those predicates, so their chosen values agree.
  simp only [pairingIn]
  congr! 1
  ext t
  rw [baseChange_pairing, IsScalarTower.algebraMap_apply T R S,
    (FaithfulSMul.algebraMap_injective R S).eq_iff]

end IsValuedIn

/-- Extension of scalars along a flat algebra preserves reducedness: a pair of roots that becomes
linearly dependent over `S` was already linearly dependent over `R`. -/
instance isReduced_baseChange [Flat R S] [P.IsReduced] : (P.baseChange S).IsReduced := by
  refine ⟨fun i j h ↦ ?_⟩
  have hR : ¬ LinearIndependent R ![P.root i, P.root j] := by
    refine fun hR ↦ h ?_
    convert Flat.linearIndependent_one_tmul (S := S) hR using 1
    ext k
    fin_cases k <;> rfl
  rcases IsReduced.eq_or_eq_neg i j hR with hij | hij <;> simp [hij, tmul_neg]

/-- For finitely many roots and a domain `S` of characteristic zero, two roots of the extension are
linearly independent exactly when the corresponding roots of `P` are: both conditions say that
their Coxeter weight is not `4`. -/
theorem linearIndependent_pair_root_baseChange_iff [Finite ι] [IsDomain S] [CharZero S]
    (i j : ι) :
    LinearIndependent S ![(P.baseChange S).root i, (P.baseChange S).root j] ↔
      LinearIndependent R ![P.root i, P.root j] := by
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R S).isDomain
  have : CharZero R := (algebraMap R S).charZero
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive S (S ⊗[R] M) := .of_isPerfPair (P.baseChange S).toLinearMap
  rw [linearIndependent_iff_coxeterWeight_ne_four, linearIndependent_iff_coxeterWeight_ne_four,
    baseChange_coxeterWeight, ← map_ofNat (algebraMap R S) 4,
    (FaithfulSMul.algebraMap_injective R S).ne_iff]

/-- For finitely many roots and a domain `S` of characteristic zero, extension of scalars preserves
reducedness, whether or not `S` is flat over `R`. -/
theorem isReduced_baseChange_of_charZero [Finite ι] [IsDomain S] [CharZero S] [P.IsReduced] :
    (P.baseChange S).IsReduced := by
  refine ⟨fun i j h ↦ ?_⟩
  rw [linearIndependent_pair_root_baseChange_iff] at h
  rcases IsReduced.eq_or_eq_neg i j h with hij | hij <;> simp [hij, tmul_neg]

/-- The root span of the extension is the extension of the root span. -/
theorem rootSpan_baseChange : (P.baseChange S).rootSpan S = (P.rootSpan R).baseChange S := by
  rw [Submodule.baseChange_span, ← range_comp]
  exact congrArg (fun f ↦ span S (range f)) (funext (P.baseChange_root S)).symm

variable {P S} in
/-- The `R`-span of the roots of the extension is the image of the `R`-span of the roots. For a root
datum this describes the root lattice of its rational extension. -/
theorem mem_rootSpan_baseChange_iff {y : S ⊗[R] M} :
    y ∈ (P.baseChange S).rootSpan R ↔ ∃ x ∈ P.rootSpan R, 1 ⊗ₜ x = y := by
  have h : (P.baseChange S).rootSpan R = (P.rootSpan R).map (TensorProduct.mk R S M 1) := by
    rw [rootSpan, Submodule.map_span, ← range_comp]
    exact congrArg (fun f ↦ span R (range f)) (funext (P.baseChange_root S))
  rw [h, Submodule.mem_map]
  simp only [TensorProduct.mk_apply]

/-- **The quotient by the roots commutes with extension of scalars**: the kernel of the extension of
the projection `M → M ⧸ RΦ` is the root span of the extension. -/
theorem ker_baseChange_mkQ_rootSpan :
    LinearMap.ker ((P.rootSpan R).mkQ.baseChange S) = (P.baseChange S).rootSpan S := by
  rw [LinearMap.ker_baseChange_of_surjective _ _ (Submodule.mkQ_surjective _), Submodule.ker_mkQ,
    rootSpan_baseChange]

variable {P} in
/-- Two weights of the extension have the same image in `S ⊗ (M ⧸ RΦ)` exactly when they agree
modulo the root span of the extension. -/
theorem baseChange_mkQ_rootSpan_eq_iff {x y : S ⊗[R] M} :
    (P.rootSpan R).mkQ.baseChange S x = (P.rootSpan R).mkQ.baseChange S y ↔
      (Submodule.Quotient.mk x : (S ⊗[R] M) ⧸ (P.baseChange S).rootSpan S) =
        Submodule.Quotient.mk y := by
  rw [Submodule.Quotient.eq, ← ker_baseChange_mkQ_rootSpan, LinearMap.sub_mem_ker_iff]

/-- The coroot span of the extension is the extension of the coroot span. -/
theorem corootSpan_baseChange :
    (P.baseChange S).corootSpan S = (P.corootSpan R).baseChange S := by
  rw [Submodule.baseChange_span, ← range_comp]
  exact congrArg (fun f ↦ span S (range f)) (funext (P.baseChange_coroot S)).symm

/-- The extension of a root system is a root system. -/
instance isRootSystem_baseChange [P.IsRootSystem] : (P.baseChange S).IsRootSystem where
  span_root_eq_top := by
    rw [← rootSpan, rootSpan_baseChange, rootSpan, IsRootSystem.span_root_eq_top,
      Submodule.baseChange_top]
  span_coroot_eq_top := by
    rw [← corootSpan, corootSpan_baseChange, corootSpan, IsRootSystem.span_coroot_eq_top,
      Submodule.baseChange_top]

end RootPairing
