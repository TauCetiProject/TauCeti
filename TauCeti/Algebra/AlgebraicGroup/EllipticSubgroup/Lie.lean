/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
public import TauCeti.GroupTheory.Subgroup.Elliptic
public import TauCeti.RepresentationTheory.Invariants.Quotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# Elliptic subgroups and the adjoint representation

Let `J` be an affine group of finite type over an algebraically closed field `k` of characteristic
zero, let `N` be a closed subgroup of `J`, and let `Γ` be a subgroup of `J(k)`. Then `Γ` is elliptic
in `N(k)` (`Subgroup.IsEllipticIn`) if the centralizer of `Γ` in `N(k)` is finite modulo the
elements of `N(k)` that are central in `J(k)`.

Both groups are the rational points of closed subgroups of `N`, and their Lie algebras are the
spaces of the vectors of `Lie N` that the adjoint action of `Γ`, respectively of `J(k)`, fixes. So
`Γ` is elliptic exactly when each vector of `Lie N` that `Γ` fixes is fixed by `J(k)`.

Suppose moreover that `N` is normal with reductive identity component and that `Γ` and `N(k)`
generate `J(k)`. Let `Ad⁰` be the quotient of `Lie N` by the vectors that `N(k)` fixes; this is the
quotient by the Lie algebra of the centre of `N`. Then `Γ` is elliptic exactly when `Ad⁰` has no
nonzero vector fixed by `Γ`. Nothing is assumed about the action of `Γ` itself on `Lie N`.

For a Langlands parameter `σ` with values in the `L`-group `J` of a reductive group, `N` is the dual
group and `Γ` is the image of `σ`. The image and `N(k)` generate `J(k)`, and the criterion reads
`H⁰(σ, Ad⁰) = 0`. The condition that they generate `J(k)` cannot be omitted. For example let `J` be
the semidirect product of `N = 𝔾ₘ` and a group of order two acting by inversion, and let `Γ` be
trivial. Then `Ad⁰ = 0`, but the centralizer of `Γ` in `N(k)` is `kˣ` and only `±1` is central.

## Main results

* `Subgroup.isEllipticIn_quotientPointsSubgroup_iff`: `Γ` is elliptic in `N(k)` exactly when each
  vector of `Lie N` fixed by `Γ` is fixed by `J(k)`.
* `Subgroup.isEllipticIn_quotientPointsSubgroup_iff_invariants_eq_bot`: the criterion by `Ad⁰`.

## References

* [V. Lafforgue, X. Zhu, *Décomposition au-dessus des paramètres de Langlands
  elliptiques*](https://arxiv.org/abs/1811.07976), §§1–3.
* [D. Ciubotaru, M. Harris, *On the generalized Ramanujan conjecture over function
  fields*](https://arxiv.org/abs/2311.15300), §5.
-/

public section

open WithConv TauCeti TauCeti.HopfIdeal

universe u

namespace Subgroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {I : HopfIdeal k H} {Γ : Subgroup (WithConv (H →ₐ[k] k))}

/-- **Ellipticity on the Lie algebra.** Over an algebraically closed field of characteristic zero,
let `N` be the closed subgroup defined by `I`. The subgroup `Γ` is elliptic in `N(k)` exactly when
each vector of `Lie N` that the adjoint action of `Γ` fixes is fixed by every rational point of the
ambient group. -/
theorem isEllipticIn_quotientPointsSubgroup_iff :
    IsEllipticIn Γ (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) ↔
      ∀ d ∈ I.lieSubalgebra (B := k), (∀ γ ∈ Γ, Derivation.adjointRepresentation k H k γ d = d) →
        ∀ g, Derivation.adjointRepresentation k H k g d = d := by
  have hC (S : Set (WithConv (H →ₐ[k] k))) :
      CommHopfAlgCat.quotientPointsSubgroup H.obj (pointCentralizer S ⊔ I) (CommAlgCat.of k k) =
        centralizer S ⊓ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k) := by
    rw [CommHopfAlgCat.quotientPointsSubgroup_sup]
    -- The lemma is about `CommHopfAlgCat.of k H`, which is `H.obj` by eta for structures.
    exact congrArg (· ⊓ _) (quotientPointsSubgroup_pointCentralizer S)
  rw [isEllipticIn_def, ← centralizer_univ, ← hC, ← hC,
    isFiniteRelIndex_quotientPointsSubgroup_iff_lieSubalgebra_le]
  simp only [IsMemLE.le_iff_mem_imp_mem, mem_lieSubalgebra_sup_iff,
    mem_lieSubalgebra_pointCentralizer_iff, Set.mem_univ, true_imp_iff, SetLike.mem_coe]
  exact ⟨fun h d hd hΓ ↦ (h ⟨hΓ, hd⟩).1, fun h d hd ↦ ⟨h d hd.2 hd.1, hd.2⟩⟩

/-- Over an algebraically closed field of characteristic zero, let `N` be a normal closed subgroup.
A subgroup `Γ` is elliptic in `N(k)` exactly when the vectors of `Lie N` fixed by `Γ` are fixed by
the ambient group. -/
theorem isEllipticIn_quotientPointsSubgroup_iff_invariants_le (hI : I.IsNormal) :
    IsEllipticIn Γ (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) ↔
      Representation.invariants ((hI.adjointRepresentation k).comp Γ.subtype) ≤
        Representation.invariants (hI.adjointRepresentation k) := by
  rw [isEllipticIn_quotientPointsSubgroup_iff]
  simp only [IsMemLE.le_iff_mem_imp_mem, Representation.mem_invariants, Subtype.forall,
    Subtype.ext_iff, hI.coe_adjointRepresentation_apply, MonoidHom.comp_apply, coe_subtype]

/-- **Ellipticity and the adjoint representation modulo the centre.** Over an algebraically closed
field of characteristic zero, let `N` be a normal closed subgroup of the affine group `J`, with
reductive identity component, and let `Γ` be a subgroup of `J(k)` that generates `J(k)` together
with `N(k)`. Then `Γ` is elliptic in `N(k)` exactly when the quotient `Ad⁰` of `Lie N` by the
vectors fixed by `N(k)` has no nonzero vector fixed by `Γ`. -/
theorem isEllipticIn_quotientPointsSubgroup_iff_invariants_eq_bot (hI : I.IsNormal)
    (hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent
      (FiniteTypeCommHopfAlgCat.quotient H I)))
    (hΓ : Γ ⊔ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k) = ⊤) :
    haveI := CommHopfAlgCat.quotientPointsSubgroup_normal H.obj I hI (CommAlgCat.of k k)
    IsEllipticIn Γ (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) ↔
      Representation.invariants (((hI.adjointRepresentation k).modInvariants
        (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k))).comp Γ.subtype) =
          ⊥ := by
  have := CommHopfAlgCat.quotientPointsSubgroup_normal H.obj I hI (CommAlgCat.of k k)
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient H I) := HopfAlgebra.isReduced_of_charZero k _
  have := hI.isSemisimpleRepresentation_adjointRepresentation_comp I
    ((linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent_of_isAlgClosed _).mpr
      hred)
  rw [isEllipticIn_quotientPointsSubgroup_iff_invariants_le hI,
    Representation.invariants_modInvariants_eq_bot_iff hΓ]

end Subgroup
