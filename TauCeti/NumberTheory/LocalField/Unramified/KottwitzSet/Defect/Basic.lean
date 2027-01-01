/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj.Product
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Rank.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet
public import TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Central
import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.ChangeOfRepresentative
import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Product

/-!
# The defect of a `σ`-conjugacy class

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension and `σ` the Frobenius. Let `G` be an affine group over `E`, and for `b ∈ G(Breve E)` let
`J_b` be its algebraic `σ`-centralizer, an affine group over `E`. The defect of `b` is the integer

`def_G(b) = rank_E G - rank_E J_b`,

where `rank_E` is the split rank (`TauCeti.splitRank`). For a group of finite type this is the
largest dimension of a split torus over `E` that is a closed subgroup. For a group in which these
dimensions are unbounded, `rank_E` is `0` by convention. Since `σ`-conjugate elements have
isomorphic `σ`-centralizers, the defect is a function on Kottwitz's set `B(G)`.

The defect is usually considered for connected reductive `G`. The definition and the results of this
file need only that `G` is an affine group, for some results of finite type.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.defect`: the defect of a class in `B(G)`.

## Main results

In the namespace `TauCeti.MaxUnramifiedCompletion`:

* `splitRank_sigmaCentralizer_eq_of_mk_eq_mk`: the split rank of `J_b` depends only on the class
  of `b`.
* `KottwitzSet.defect_mk`: the formula `rank_E G - rank_E J_b`.
* `KottwitzSet.defect_mk_of_isCentralPoint`, `KottwitzSet.defect_mk_one`,
  `KottwitzSet.defect_eq_zero_of_isCocomm`: the defect of the class of a central element is `0`, in
  particular that of the class of `1` and that of every class of a commutative group.
* `KottwitzSet.defect_tensorProduct`: the defect is additive for products of groups of finite type.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), Section 2.2.
* R. E. Kottwitz, *Dimensions of Newton strata in the adjoint quotient of reductive groups*,
  Pure Appl. Math. Q. 2 (2006), Section 1.9.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H]

/-- The split rank of the `σ`-centralizer `J_b` depends only on the `σ`-conjugacy class of `b`. -/
theorem splitRank_sigmaCentralizer_eq_of_mk_eq_mk {b c : WithConv (H →ₐ[E] Breve E)}
    (h : (.mk _ b : KottwitzSet E H) = .mk _ c) :
    splitRank E (sigmaCentralizer b) = splitRank E (sigmaCentralizer c) := by
  obtain ⟨g, hg⟩ := MonoidHom.TwistedConjClasses.mk_eq_mk_iff.1 h
  exact (_root_.CommHopfAlgCat.ofIso
    ((CommHopfAlgCat.twistedCentralizerPointsIso
      (fun _ ↦ frobenius_eq_self_iff.1) c).isoOfTwistedConj
        (CommHopfAlgCat.twistedCentralizerPointsIso
          (fun _ ↦ frobenius_eq_self_iff.1) b) g hg)).splitRank_congr

namespace KottwitzSet

/-- **The defect of a `σ`-conjugacy class** `[b]` in `G(Breve E)`: the integer
`rank_E G - rank_E J_b`, where `rank_E` is the split rank over `E` and `J_b` is the algebraic
`σ`-centralizer of `b`. -/
noncomputable def defect : KottwitzSet E H → ℤ :=
  MonoidHom.TwistedConjClasses.lift
    (fun b ↦ (splitRank E H - splitRank E (sigmaCentralizer b) : ℤ)) fun x _ ↦
      congrArg (fun r : ℕ ↦ (splitRank E H - r : ℤ)) (splitRank_sigmaCentralizer_eq_of_mk_eq_mk
        (MonoidHom.TwistedConjClasses.mk_eq_mk_iff.2 ⟨x, rfl⟩))

/-- The defect of the class of `b` is `rank_E G - rank_E J_b`. -/
theorem defect_mk (b : WithConv (H →ₐ[E] Breve E)) :
    defect (.mk _ b : KottwitzSet E H) = splitRank E H - splitRank E (sigmaCentralizer b) :=
  MonoidHom.TwistedConjClasses.lift_mk _ _ b

/-- **The defect of the class of a central element is `0`.** -/
theorem defect_mk_of_isCentralPoint {b : WithConv (H →ₐ[E] Breve E)}
    (hb : HopfAlgebra.IsCentralPoint b) : defect (.mk _ b : KottwitzSet E H) = 0 := by
  rw [defect_mk, sub_eq_zero, Nat.cast_inj]
  exact (_root_.CommHopfAlgCat.ofIso
    (CommHopfAlgCat.twistedCentralizerIsoOfIsCentralPoint
      (fun _ ↦ frobenius_eq_self_iff.1) hb)).splitRank_congr.symm

variable (E H) in
/-- The defect of the class of `1` is `0`. -/
@[simp]
theorem defect_mk_one : defect (.mk _ 1 : KottwitzSet E H) = 0 :=
  defect_mk_of_isCentralPoint HopfAlgebra.isCentralPoint_one

/-- If `G` is commutative, for instance a torus, then every class in `B(G)` has defect `0`. -/
@[simp]
theorem defect_eq_zero_of_isCocomm [Coalgebra.IsCocomm E H] (c : KottwitzSet E H) :
    defect c = 0 := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  exact defect_mk_of_isCentralPoint (HopfAlgebra.isCentralPoint_of_isCocomm b)

variable [Algebra.FiniteType E H] {H' : Type u} [CommRing H'] [HopfAlgebra E H']
  [Algebra.FiniteType E H']

/-- **The defect is additive for products.** If `G` and `G'` are of finite type, then the defect of
a class in `B(G × G')` is the sum of the defects of its two components. -/
theorem defect_tensorProduct (c : KottwitzSet E (H ⊗[E] H')) :
    defect c = defect (AlgHom.TwistedConjClasses.tensorProductEquiv _ H H' c).1 +
      defect (AlgHom.TwistedConjClasses.tensorProductEquiv _ H H' c).2 := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  have h : splitRank E (sigmaCentralizer b) = _ + _ :=
    (_root_.CommHopfAlgCat.ofIso
      (CommHopfAlgCat.twistedCentralizerTensorProductIso
        (fun _ ↦ frobenius_eq_self_iff.1) b)).splitRank_congr.trans splitRank_tensorProduct
  rw [AlgHom.TwistedConjClasses.tensorProductEquiv_apply, AlgHom.TwistedConjClasses.mapDomain_mk,
    AlgHom.TwistedConjClasses.mapDomain_mk, defect_mk, defect_mk, defect_mk, h,
    splitRank_tensorProduct, sigmaCentralizer_def, sigmaCentralizer_def]
  push_cast
  ring

/-- If `G` and `G'` are of finite type, then the defect of the class in `B(G × G')` with components
`c` and `c'` is the sum of the defects of `c` and `c'`. -/
@[simp]
theorem defect_tensorProductEquiv_symm (c : KottwitzSet E H) (c' : KottwitzSet E H') :
    defect ((AlgHom.TwistedConjClasses.tensorProductEquiv _ H H').symm (c, c')) =
      defect c + defect c' := by
  rw [defect_tensorProduct, Equiv.apply_symm_apply]

end KottwitzSet

end TauCeti.MaxUnramifiedCompletion
