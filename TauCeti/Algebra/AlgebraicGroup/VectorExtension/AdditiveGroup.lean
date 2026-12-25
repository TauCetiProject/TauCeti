/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Basic
import TauCeti.Algebra.AlgebraicGroup.VectorExtension.KernelAction
import TauCeti.Algebra.AlgebraicGroup.VectorExtension.Splitting

/-!
# Extensions of linearly reductive groups by the additive group split

Let `1 → 𝔾ₐ → E → D → 1` be an extension of affine groups over a field `k`, with `D` reduced and
linearly reductive, for instance a torus. Then it splits: some homomorphism `D → E` is a section
of `E → D`.

The splitting theorem for extensions by vector groups
(`TauCeti.CommHopfAlgCat.IsShortExact.exists_comp_eq_id_of_linearlyReductive`) asks that `D` act
linearly on the kernel. In characteristic zero this is automatic. In characteristic `p` a reduced
group acts on `𝔾ₐ` through a character
(`TauCeti.CommHopfAlgCat.IsShortExact.exists_groupLike_conj_eq`), so for the kernel `𝔾ₐ` it is again
automatic. It is not automatic for `𝔾ₐⁿ` with `n ≥ 2`, where `𝔾ₘ` can act by
`(x, y) ↦ (tx, ty + (tᵖ - t)xᵖ)`, nor for nonreduced `D`.

## Main declarations

* `TauCeti.CommHopfAlgCat.IsShortExact.exists_comp_eq_id_of_isReduced_of_linearlyReductive`: an
  extension of a reduced linearly reductive group by `𝔾ₐ` splits.

## References

* J. S. Milne, *Algebraic Groups* (2017), the proof of Theorem 16.33(d), p. 336.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat.IsShortExact

universe u

variable {k : Type u} [Field k] {D E : _root_.CommHopfAlgCat.{u} k}
  {p : D ⟶ E} {i : E ⟶ _root_.CommHopfAlgCat.of k (SymmetricAlgebra k k)}

/-- **An extension of a reduced linearly reductive group by the additive group splits.** There is no
hypothesis on the characteristic of the field. -/
theorem exists_comp_eq_id_of_isReduced_of_linearlyReductive [IsReduced D] (h : IsShortExact p i)
    (hD : linearlyReductiveCommHopfAlgProperty k D) : ∃ σ : E ⟶ D, p ≫ σ = 𝟙 D := by
  obtain ⟨χ, hχ⟩ := h.exists_groupLike_conj_eq
  let b : Module.Basis Unit k (Module.Dual k k) := (Module.Basis.singleton Unit k).dualBasis
  let _ : Comodule k D (Module.Dual k k) := Comodule.ofGroupLike b (fun _ ↦ χ) fun _ ↦
    χ.isGroupLikeElem_val
  have hcoact (φ : Module.Dual k k) :
      Comodule.coact (R := k) (C := D) φ = φ ⊗ₜ[k] (χ : D) := by
    obtain ⟨c, rfl⟩ : ∃ c : k, c • b () = φ := ⟨b.repr φ (), by simpa using b.sum_repr φ⟩
    rw [map_smul, ← TensorProduct.smul_tmul']
    exact congrArg (c • ·) (Comodule.ofGroupLike_coact_basis b _ _ ())
  refine h.exists_comp_eq_id_of_linearlyReductive hD ?_
  intro A e x
  rw [hχ]
  congr 1
  rw [MulEquiv.symm_apply_eq]
  apply Multiplicative.toAdd.injective
  rw [toAdd_ofAdd, AdditiveGroup.toAdd_gaPointsMulEquiv, AdditiveGroup.toAdd_gaPointsMulEquiv]
  induction x using TensorProduct.inductionOn with
  | tmul a φ =>
    rw [Comodule.endOfPoint_tmul, hcoact, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
      TensorProduct.smul_tmul', AdditiveGroup.tensorPointsMulEquiv_tmul_apply_ι,
      AdditiveGroup.tensorPointsMulEquiv_tmul_apply_ι, smul_eq_mul, mul_smul_comm, mul_comm a,
      AlgHom.toLinearMap_apply, BialgHom.mapDomain_apply_apply]
  | add x y hx hy =>
    simp only [AdditiveGroup.tensorPointsMulEquiv_apply_ι, map_add, LinearMap.add_apply,
      mul_add] at hx hy ⊢
    rw [hx, hy]

end TauCeti.CommHopfAlgCat.IsShortExact
