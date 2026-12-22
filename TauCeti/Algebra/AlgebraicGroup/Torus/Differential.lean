/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Differentiated torus actions

A tangent vector coming from a split torus over a commutative ring has eigenspaces
spanning every rational representation. Over an algebraically closed field this applies
to every torus.
The representation can have arbitrary dimension, and the homomorphism from the torus
need not be a closed immersion.

The eigenspace decomposition is transported from
`DiagonalizableGroup.iSup_eigenspace_differential_eq_top` through a splitting isomorphism.
It applies in every characteristic, even when distinct characters have equal differentials.
In characteristic zero some tangent vector of a split torus separates any given finite set of
characters (`SplitTorus.exists_derivation_injOn`).

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2 and I.7.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 12 and 22.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v w

section Split

variable {k : Type u} [CommRing k] {T : FiniteTypeCommHopfAlgCat.{u, u} k}
variable {H : Type v} [CommRing H] [Bialgebra k H]
variable (V : Type w) [AddCommGroup V] [Module k V] [Comodule k H V]

/-- A tangent vector coming from a split torus has eigenspaces spanning any rational
representation, without a dimension or characteristic restriction. -/
theorem splitTorusCommHopfAlgProperty.iSup_eigenspace_differential_eq_top
    (hT : splitTorusCommHopfAlgProperty k T) (f : H →ₐc[k] T)
    (d : Derivation k T (Bialgebra.CounitAlgebra k T k)) :
    ⨆ μ : k, Module.End.eigenspace
      (Comodule.differential (R := k) (H := H) (M := V) (derivationComp f d)) μ = ⊤ := by
  obtain ⟨n, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff k T).mp hT
  let e := _root_.CommHopfAlgCat.ofIso
    ((forget₂ (FiniteTypeCommHopfAlgCat k) (_root_.CommHopfAlgCat k)).mapIso i)
  have hd := derivationComp_derivationComp_eq_self_of_comp_eq_id
    e.toBialgHom e.symm.toBialgHom e.comp_symm d
  have h := DiagonalizableGroup.iSup_eigenspace_differential_eq_top V
    (e.symm.toBialgHom.comp f) (derivationComp e.toBialgHom d)
  simpa only [derivationComp_comp, LinearMap.comp_apply, hd] using h

end Split

section Separation

open SplitTorus

/-- The tangent basis vector of index `i` of a split torus differentiates the character `x` to its
`i`-th exponent. -/
theorem SplitTorus.algEquivSelf_tangentBasis_single {R B I : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Finite I] (i : I) (x : Multiplicative (I →₀ ℤ)) :
    Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R (Multiplicative (I →₀ ℤ))) B
      (tangentBasis (R := R) (B := B) i (MonoidAlgebra.single x 1)) = (x.toAdd i : B) := by
  rw [tangentBasis_apply]
  simp only [derivationCompLieHom_apply, algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
    BialgHom.cocharacter_id_single, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
    toAdd_ofAdd, FunLike.evalAddMonoidHom_apply]
  rw [← LaurentPolynomial.T, MultiplicativeGroup.tangentLinearEquiv_symm_apply_T, zsmul_one]

/-- **Some tangent vector of a split torus separates any finite set of characters** in
characteristic zero. -/
theorem SplitTorus.exists_derivation_injOn {K I : Type*} [Field K] [CharZero K] [Finite I]
    {s : Set (Multiplicative (I →₀ ℤ))} (hs : s.Finite) :
    ∃ d : Derivation K (MonoidAlgebra K (Multiplicative (I →₀ ℤ)))
        (Bialgebra.CounitAlgebra K (MonoidAlgebra K (Multiplicative (I →₀ ℤ))) K),
      s.InjOn fun x ↦ Bialgebra.CounitAlgebra.algEquivSelf K
        (MonoidAlgebra K (Multiplicative (I →₀ ℤ))) K (d (MonoidAlgebra.single x 1)) := by
  let C := Bialgebra.CounitAlgebra K (MonoidAlgebra K (Multiplicative (I →₀ ℤ))) K
  let ev (x : Multiplicative (I →₀ ℤ)) :
      Module.Dual K (Derivation K (MonoidAlgebra K (Multiplicative (I →₀ ℤ))) C) :=
    { toFun d := Bialgebra.CounitAlgebra.algEquivSelf K _ K (d (MonoidAlgebra.single x 1))
      map_add' _ _ := map_add _ _ _
      map_smul' c d := algEquivSelf_derivation_smul_apply c d _ }
  have := hs.to_subtype
  obtain ⟨d, hd⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun p : {p : s × s // p.1 ≠ p.2} ↦ ev p.val.1 - ev p.val.2) fun ⟨⟨x, y⟩, hxy⟩ ↦ by
      obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp fun h ↦
        hxy (Subtype.ext (Multiplicative.toAdd.injective h))
      refine ⟨tangentBasis i, ?_⟩
      rw [LinearMap.sub_apply, sub_ne_zero]
      refine fun h ↦ hi (Int.cast_injective (α := K) ?_)
      exact (algEquivSelf_tangentBasis_single i x.val).symm.trans
        (h.trans (algEquivSelf_tangentBasis_single i y.val))
  refine ⟨d, fun x hx y hy hxy ↦ by_contra fun hne ↦ ?_⟩
  exact hd ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h ↦ hne (congrArg Subtype.val h)⟩ (sub_eq_zero.mpr hxy)

end Separation

variable {k : Type u} [Field k] {T : FiniteTypeCommHopfAlgCat.{u, u} k}
variable {H : Type v} [CommRing H] [Bialgebra k H]
variable (V : Type w) [AddCommGroup V] [Module k V] [Comodule k H V]

/-- Over an algebraically closed field, a tangent vector coming from any torus has
eigenspaces spanning every rational representation. -/
theorem torusCommHopfAlgProperty.iSup_eigenspace_differential_eq_top [IsAlgClosed k]
    (hT : torusCommHopfAlgProperty k T) (f : H →ₐc[k] T)
    (d : Derivation k T (Bialgebra.CounitAlgebra k T k)) :
    ⨆ μ : k, Module.End.eigenspace
      (Comodule.differential (R := k) (H := H) (M := V) (derivationComp f d)) μ = ⊤ :=
  (hT.split k T).iSup_eigenspace_differential_eq_top V f d

end TauCeti
