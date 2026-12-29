/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.GradeTwoOrbit

/-!
# The grade-zero subgroup of an `sl₂` triple

Let `G = Spec H` be an affine group of finite type over a field `k` of characteristic zero, and
let `(h, e, f)` be an `sl₂` triple in `𝔤 = Lie(G)` with cocharacter `λ = t.cocharacter : 𝔾ₘ → G`
(`IsSl2Triple.cocharacter`). The grading of `𝔤` by the eigenvalues of `ad h` is the weight grading
of `λ`, and its grade-zero part `𝔤(0) = ker (ad h)` is the Lie algebra of two closed subgroups:
the dynamic Levi subgroup `G(0) = Z_G(λ)` of `λ` (`TauCeti.Cocharacter.leviDefiningHopfIdeal`),
and the centralizer `C_G(h)` of `h` (`TauCeti.centralizerHopfIdeal`). The first is contained in the
second (`IsSl2Triple.centralizerHopfIdeal_le_leviDefiningHopfIdeal_cocharacter`).

This file identifies them up to components: when `G` is connected, `G(0)` is the identity
component `C_G(h)°` (`IsSl2Triple.leviDefiningHopfIdeal_cocharacter_eq_identityComponent`), as an
equality of closed subgroup schemes. Both groups are geometrically connected with Lie algebra
`𝔤(0)`, and in characteristic zero a geometrically connected closed subgroup is determined by its
Lie algebra (`TauCeti.HopfIdeal.eq_of_lieSubalgebra_eq_of_geometricallyConnected`).

Over an algebraically closed field, any two `sl₂` triples `(h, e, f)` and `(h, e', f')` sharing
their neutral element are conjugate under a rational point of `G(0)`, without any connectedness
hypothesis on `G`:
`IsSl2Triple.exists_mem_quotientPointsSubgroup_leviDefiningHopfIdeal_cocharacter_adDerivation_eq`.
It applies the conjugacy theorem for closed subgroups of `C_G(h)` with Lie algebra `𝔤(0)`
(`IsSl2Triple.exists_mem_quotientPointsSubgroup_basePointsRepresentation_eq_of_lieSubalgebra_le`)
to `G(0)`.

## References

* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*,
  Van Nostrand Reinhold, 1993, §§3.3–3.4.
* J. C. Jantzen, *Nilpotent orbits in representation theory*, in *Lie theory*, Progr. Math. 228,
  Birkhäuser, 2004, Chapter 5.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed., §2.1.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace IsSl2Triple

universe u

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {h e f e' f' : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- **The grade-zero subgroup of an `sl₂` triple is the connected centralizer of `h`.** For a
connected affine group `G` of finite type over a field of characteristic zero and an `sl₂` triple
`(h, e, f)` in `Lie(G)`, the dynamic Levi subgroup `G(0) = Z_G(λ)` of the cocharacter `λ` of the
triple is the identity component `C_G(h)°` of the centralizer of `h`, as closed subgroup schemes
of `G`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_identityComponent
    [ConnectedSpace (PrimeSpectrum H)] (t : IsSl2Triple h e f) :
    leviDefiningHopfIdeal t.cocharacter =
      (centralizerHopfIdeal (FiniteTypeCommHopfAlgCat.of k H)
        ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm h)).identityComponent := by
  -- By Cartier's theorem `G` is smooth, so the dynamic Levi of `λ` is geometrically connected.
  have : Algebra.Smooth k H := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_charZero k (_root_.CommHopfAlgCat.of k H))
  refine HopfIdeal.eq_of_lieSubalgebra_eq_of_geometricallyConnected
    (K := _root_.CommHopfAlgCat.of k H)
    (BialgHom.geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal _)
    (HopfIdeal.geometricallyConnected_identityComponent _) ?_
  rw [HopfIdeal.lieSubalgebra_identityComponent]
  exact t.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal

attribute [local instance] Derivation.adjointComodule

/-- **Conjugacy of `sl₂` triples under the grade-zero subgroup.** Over an algebraically closed
field of characteristic zero, two `sl₂` triples `(h, e, f)` and `(h, e', f')` in the Lie algebra of
an affine group `G` of finite type that share their neutral element `h` are conjugate under a
rational point `g` of the dynamic Levi subgroup `G(0) = Z_G(λ)` of the cocharacter `λ` of the first
triple: `Ad(g)` fixes `h` and carries `e` to `e'` and `f` to `f'`. -/
theorem exists_mem_quotientPointsSubgroup_leviDefiningHopfIdeal_cocharacter_adDerivation_eq
    [IsAlgClosed k] (t : IsSl2Triple h e f) (t' : IsSl2Triple h e' f') :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
        (leviDefiningHopfIdeal t.cocharacter) (CommAlgCat.of k k),
      Derivation.adDerivation k (Derivation.pointInCounitAlgebra k g) h = h ∧
        Derivation.adDerivation k (Derivation.pointInCounitAlgebra k g) e = e' ∧
        Derivation.adDerivation k (Derivation.pointInCounitAlgebra k g) f = f' := by
  -- Move both triples to the cotangent dual, where the conjugacy theorem for closed subgroups of
  -- `C_G(h)` with Lie algebra `𝔤(0)` applies to `G(0)`.
  set c := (Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm
  obtain ⟨g, hg, hh, he, hf⟩ :=
    exists_mem_quotientPointsSubgroup_basePointsRepresentation_eq_of_lieSubalgebra_le
      (t.mapLieEquiv c) (t'.mapLieEquiv c)
      t.centralizerHopfIdeal_le_leviDefiningHopfIdeal_cocharacter
      t.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal.ge
  -- On the cotangent dual, a rational point acts on `c d` as `Ad(g)` acts on `d`.
  have hc (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
      c (Derivation.adDerivation k (Derivation.pointInCounitAlgebra k g) d) =
        Comodule.basePointsRepresentation (Module.Dual k (Bialgebra.CotangentSpace k H)) g
          (c d) := by
    rw [Derivation.basePointsRepresentation_cotangentDualLieEquiv_symm,
      Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm]
  exact ⟨g, hg, c.injective ((hc h).trans hh), c.injective ((hc e).trans he),
    c.injective ((hc f).trans hf)⟩

end IsSl2Triple
