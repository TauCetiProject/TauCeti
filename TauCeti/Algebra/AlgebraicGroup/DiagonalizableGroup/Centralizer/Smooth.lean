/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.FixedPointIdeal

/-!
# Smoothness of centralizers of diagonalizable subgroups

Let `G = Spec H` be an affine group scheme over a commutative ring `R` and let `π : H →ₐc[R] R[X]`
present a homomorphism `D(X) → G` from the diagonalizable group of a commutative group `X`. This
file proves that the centralizer `Z_G(D(X))` is formally smooth whenever `G` is, and hence smooth
when `G` is a smooth affine group of finite type, over any base ring.

The proof identifies the centralizer with a fixed-point subscheme. The group `D(X)` acts on `G` by
conjugation, `(g, t) ↦ π(t) g π(t)⁻¹`, which makes `H` a comodule algebra over `R[X]`
(`BialgHom.conjugationComoduleAlgebra`). Its fixed points are exactly the points of `G` commuting
with `D(X)`, so the centralizer ideal is the fixed-point ideal of this action
(`BialgHom.centralizerHopfIdeal_toIdeal_eq_fixedPointIdeal`). The fixed-point subscheme of a
formally smooth affine scheme under a diagonalizable action is formally smooth
(`TauCeti.ComoduleAlgebra.formallySmooth_quotient_fixedPointIdeal`).

No reductivity, connectedness, finite-type or field hypothesis is used, and `π` need not be
injective on points. The statement applies in particular to the centralizer of a maximal torus and
to the centralizer of the kernel of a root, and recovers smoothness of the dynamic Levi subgroup
`Z_G(λ)` of a cocharacter, which is the centralizer of its image.

## Main declarations

* `BialgHom.centralizerHopfIdeal_toIdeal_eq_fixedPointIdeal`: the centralizer is the fixed-point
  subscheme of the conjugation action.
* `BialgHom.formallySmooth_quotient_centralizerHopfIdeal`: **the centralizer of a diagonalizable
  subgroup of a formally smooth affine group is formally smooth.**
* `BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal`: **the centralizer of a
  diagonalizable subgroup of a smooth affine group of finite type is smooth.**

## References

* SGA 3, Exposé XI, Corollaire 5.3.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, Proposition A.8.10(2).
* J. S. Milne, *Algebraic Groups* (2017), Theorem 13.1.
-/

public section

open TensorProduct WithConv

namespace BialgHom

open TauCeti

universe u v w x

variable {R : Type u} {H : Type v} {X : Type w}
variable [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
variable (π : H →ₐc[R] MonoidAlgebra R X)

/-! ## The centralizer as a fixed-point subscheme -/

/-- An algebra map out of `H ⊗[R] R[X]` is unchanged by the conjugation action exactly when its
restriction to `H` commutes with the image in `G` of its restriction to `R[X]`. -/
private theorem comp_conjugationCoactAlgHom_eq_iff_commute {B : Type x} [CommRing B]
    [Algebra R B] (ψ : H ⊗[R] MonoidAlgebra R X →ₐ[R] B) :
    ψ.comp (conjugationCoactAlgHom π) = ψ.comp Algebra.TensorProduct.includeLeft ↔
      Commute (toConv (ψ.comp Algebra.TensorProduct.includeLeft))
        (mapDomain π (toConv (ψ.comp Algebra.TensorProduct.includeRight))) := by
  rw [comp_conjugationCoactAlgHom, ← ofConv_toConv (ψ.comp Algebra.TensorProduct.includeLeft),
    ofConv_injective.eq_iff, mul_inv_eq_iff_eq_mul, ofConv_toConv, commute_iff_eq, eq_comm]

/-- **A point of `G` lies in the centralizer exactly when it is a fixed point of the conjugation
action of `D(X)`.** -/
private theorem centralizerHopfIdeal_le_ker_iff_fixedPointIdeal_le_ker {B : Type x} [CommRing B]
    [Algebra R B] (q : H →ₐ[R] B) :
    (centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (q : H →+* B) ↔
      letI := conjugationComoduleAlgebra π
      Comodule.fixedPointIdeal R X H ≤ RingHom.ker (q : H →+* B) := by
  let := conjugationComoduleAlgebra π
  rw [Comodule.fixedPointIdeal_le_ker_iff,
    centralizerHopfIdeal_le_ker_iff_commute_of_injective π (toConv q) (AlgHom.id R _)
      Function.injective_id, AlgHom.id_comp, AlgHom.id_comp, AlgHom.mapValue_apply,
    ofConv_toConv]
  -- The fixed-point equation says that conjugation by the universal point of `D(X)` fixes `q`.
  have key := comp_conjugationCoactAlgHom_eq_iff_commute π
    (Algebra.TensorProduct.map q (AlgHom.id R (MonoidAlgebra R X)))
  rw [Algebra.TensorProduct.map_comp_includeLeft, Algebra.TensorProduct.map_comp_includeRight,
    AlgHom.comp_id, AlgHom.ext_iff] at key
  simp only [conjugationComoduleAlgebra_coact_apply]
  simpa using key.symm

/-- **The centralizer of a diagonalizable subgroup is the fixed-point subscheme of its conjugation
action.** -/
theorem centralizerHopfIdeal_toIdeal_eq_fixedPointIdeal :
    (centralizerHopfIdeal π).toIdeal =
      letI := conjugationComoduleAlgebra π
      Comodule.fixedPointIdeal R X H := by
  let := conjugationComoduleAlgebra π
  have hker (I : Ideal H) : RingHom.ker (Ideal.Quotient.mkₐ R I : H →+* H ⧸ I) = I :=
    Ideal.Quotient.mkₐ_ker R I
  apply le_antisymm
  · simpa only [hker] using (centralizerHopfIdeal_le_ker_iff_fixedPointIdeal_le_ker π
      (Ideal.Quotient.mkₐ R (Comodule.fixedPointIdeal R X H))).mpr (hker _).ge
  · simpa only [hker] using (centralizerHopfIdeal_le_ker_iff_fixedPointIdeal_le_ker π
      (Ideal.Quotient.mkₐ R (centralizerHopfIdeal π).toIdeal)).mp (hker _).ge

/-! ## Smoothness -/

/-- **The centralizer of a diagonalizable subgroup is formally smooth whenever the ambient affine
group is formally smooth.** No finite-type, field, connectedness or reductivity hypothesis is
needed. -/
instance formallySmooth_quotient_centralizerHopfIdeal [Algebra.FormallySmooth R H] :
    Algebra.FormallySmooth R (H ⧸ (centralizerHopfIdeal π).toIdeal) := by
  let := conjugationComoduleAlgebra π
  rw [centralizerHopfIdeal_toIdeal_eq_fixedPointIdeal]
  infer_instance

section FiniteType

variable {H : FiniteTypeCommHopfAlgCat.{u, v} R}

/-- **The centralizer of a diagonalizable subgroup of a smooth affine group of finite type is
smooth**, over any base ring. -/
theorem smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal [Algebra.Smooth R H]
    (π : H →ₐc[R] MonoidAlgebra R X) :
    smoothCommHopfAlgProperty R
      (FiniteTypeCommHopfAlgCat.quotient H (centralizerHopfIdeal π)).obj := by
  rw [smoothCommHopfAlgProperty_iff]
  -- The centralizer ideal is finitely generated, so its quotient of the finitely presented
  -- coordinate ring is finitely presented.
  exact ⟨inferInstance, Algebra.FinitePresentation.quotient (centralizerHopfIdeal_toIdeal_fg π)⟩

end FiniteType

end BialgHom
