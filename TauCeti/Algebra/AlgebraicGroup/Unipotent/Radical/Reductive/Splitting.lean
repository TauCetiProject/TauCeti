/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Exactness
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
import TauCeti.Algebra.AlgebraicGroup.PseudoReductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.AffineQuotient
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Induction
import TauCeti.Algebra.AlgebraicGroup.VectorExtension.KernelAction
import TauCeti.Algebra.AlgebraicGroup.VectorExtension.Splitting

/-!
# Splitting the unipotent radical

Let `G` be an affine group of finite type over a field of characteristic zero, with unipotent
radical `U = R_u(G)`. If `G ⧸ U` is linearly reductive, the quotient homomorphism `G → G ⧸ U` has a
section that is a homomorphism of affine groups, so `U` has a complement: a closed subgroup of `G`
that maps isomorphically onto `G ⧸ U`. If `G` is geometrically connected, `G ⧸ U` is reductive,
hence linearly reductive, and the complements of `U` are the Levi subgroups of `G`: this is
Mostow's theorem. If `G` is connected and solvable, `G ⧸ U` is a torus and the complement is a
maximal torus. The field need not be algebraically closed.

The proof is by induction along the centre of `U`
(`TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalCenter_induction_of_charZero`). Let `N` be the
centre of `U` and `Q = G ⧸ N`. Then `R_u(Q) = U ⧸ N`, so by induction `G ⧸ U` lifts to a closed
subgroup `M` of `Q`. The inverse image of `M` in `G` is an extension of `M` by the vector group `N`
(`TauCeti.CommHopfAlgCat.isShortExact_quotientMap`), which splits as `M` is linearly reductive
(`TauCeti.CommHopfAlgCat.IsShortExact.exists_comp_eq_id_of_linearlyReductive`).

## Main declarations

In the `TauCeti.FiniteTypeCommHopfAlgCat` namespace:

* `exists_comp_eq_id_of_linearlyReductive`: a quotient homomorphism onto a linearly reductive group
  whose kernel is the unipotent radical has a section.
* `exists_isIso_coinvariantsι_unipotentRadical_comp_mkQuotient`: if `G ⧸ R_u(G)` is linearly
  reductive, the unipotent radical has a complement.
* `exists_isComplement_unipotentRadicalDefiningIdeal_of_linearlyReductive`: the same, stated with
  `TauCeti.HopfIdeal.IsComplement`.
* `exists_isComplement_unipotentRadicalDefiningIdeal`: **Mostow's theorem**, a geometrically
  connected affine group of finite type over a field of characteristic zero has a Levi subgroup.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33(d), p. 336.
* G. D. Mostow, *Fully reducible subgroups of algebraic groups*, Amer. J. Math. 78 (1956), 200–221.
* G. McNinch, *Levi decompositions of a linear algebraic group*, Transform. Groups 15 (2010),
  §3.1, for Levi factors over fields that are not algebraically closed.
-/

public section

open _root_.CommHopfAlgCat

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k] [CharZero k]

namespace FiniteTypeCommHopfAlgCat

/-- **A quotient by the unipotent radical splits if it is linearly reductive.** Let `G` be an affine
group of finite type over a field of characteristic zero, and let `G → Spec D` be a quotient
homomorphism onto a linearly reductive group whose kernel is the unipotent radical, in coordinates
an injective morphism `p : D ⟶ O(G)`. Then it has a section that is a homomorphism of affine
groups, in coordinates a morphism `q` with `p ≫ q = 𝟙 D`. -/
theorem exists_comp_eq_id_of_linearlyReductive (G : FiniteTypeCommHopfAlgCat.{u, u} k)
    {D : _root_.CommHopfAlgCat.{u} k} (hD : linearlyReductiveCommHopfAlgProperty k D)
    (p : D ⟶ G.obj) (hp : Function.Injective p.hom)
    (hker : CommHopfAlgCat.kernelHopfIdeal p = unipotentRadicalDefiningIdeal G) :
    ∃ q : G.obj ⟶ D, p ≫ q = 𝟙 D := by
  refine unipotentRadicalCenter_induction_of_charZero (motive := fun G ↦ ∀ p : D ⟶ G.obj,
    Function.Injective p.hom → CommHopfAlgCat.kernelHopfIdeal p = unipotentRadicalDefiningIdeal G →
      ∃ q : G.obj ⟶ D, p ≫ q = 𝟙 D) ?_ ?_ G p hp hker
  · intro G hU p hp hker
    have hp' := p.faithfullyFlat_of_injective hp
    have hle := (HopfIdeal.le_augmentation k _ (CommHopfAlgCat.kernelHopfIdeal (𝟙 G.obj))).trans
      (hker.trans hU).ge
    obtain ⟨q, hq, -⟩ :=
      (CommHopfAlgCat.existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat p _ hp').mpr hle
    refine ⟨q, _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ hp ?_)⟩
    simpa using congr($(hq).hom (p.hom x))
  · intro Q G π _ hπ hN ih p hp hker
    have hcand := hN ▸ isUnipotentRadicalCandidate_center_unipotentRadicalDefiningIdeal G
    obtain ⟨p₁, rfl, -⟩ :=
      (CommHopfAlgCat.existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat π p hπ).mpr
        (hker.trans_le (unipotentRadicalDefiningIdeal_le G _ hcand))
    have hker₁ : CommHopfAlgCat.kernelHopfIdeal p₁ = unipotentRadicalDefiningIdeal Q := by
      refine HopfIdeal.map_injective_of_faithfullyFlat π.hom hπ ?_
      beta_reduce
      rw [← CommHopfAlgCat.kernelHopfIdeal_comp, hker,
        unipotentRadicalDefiningIdeal_eq_map_of_isUnipotentRadicalCandidate π hπ hcand]
    have hp₁ : Function.Injective p₁.hom := by
      rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp] at hp
      exact hp.of_comp
    obtain ⟨q₁, hq₁⟩ := ih p₁ hp₁ hker₁
    let J := HopfIdeal.kerOfSurjective q₁.hom (Hom.surjective_of_comp_eq_id hq₁)
    let e : CommHopfAlgCat.quotient Q.obj J ≅ D :=
      Hom.quotientKerOfSurjectiveIso q₁ (Hom.surjective_of_comp_eq_id hq₁)
    have he : e.inv = p₁ ≫ CommHopfAlgCat.mkQuotient Q.obj J :=
      (Hom.comp_mkQuotient_eq_quotientKerOfSurjectiveIso_inv hq₁).symm
    -- The centre of the unipotent radical is the vector group on its primitive elements.
    have hvec := HopfIdeal.unipotent_center (geometricallyUnipotent_unipotentRadical G)
    have := HopfAlgebra.finite_skewPrimitive_of_unipotent hvec
    have hE := (CommHopfAlgCat.isShortExact_quotientMap π hπ J).of_iso e (Iso.refl _)
      (eqToIso (congrArg (CommHopfAlgCat.quotient G.obj) hN) ≪≫
        _root_.CommHopfAlgCat.isoMk (HopfAlgebra.symmetricAlgebraPrimitiveBialgEquiv hvec).symm)
    let := hE.kernelComodule
    obtain ⟨q, hq⟩ :=
      hE.exists_comp_eq_id_of_linearlyReductive hD hE.conj_eq_endOfPoint_kernelComodule
    refine ⟨CommHopfAlgCat.mkQuotient G.obj (J.map π.hom) ≫ q, ?_⟩
    simpa [he] using hq

/-- **The unipotent radical has a complement** if the quotient by it is linearly reductive, over a
field of characteristic zero: some Hopf ideal `J` cuts out a closed subgroup that maps
isomorphically onto `G ⧸ R_u(G)`. -/
theorem exists_isIso_coinvariantsι_unipotentRadical_comp_mkQuotient
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) :
    letI := (isNormal_unipotentRadicalDefiningIdeal G).isHopfSubalgebra_coinvariants.hopfAlgebra
    linearlyReductiveCommHopfAlgProperty k
        (CommHopfAlgCat.coinvariants (isNormal_unipotentRadicalDefiningIdeal G)) →
      ∃ J : HopfIdeal k G,
        IsIso (CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G) ≫
          CommHopfAlgCat.mkQuotient G.obj J) := by
  intro hD
  let _ := (isNormal_unipotentRadicalDefiningIdeal G).isHopfSubalgebra_coinvariants.hopfAlgebra
  let ι := CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G)
  obtain ⟨q, hq⟩ := exists_comp_eq_id_of_linearlyReductive G hD ι
    (CommHopfAlgCat.faithfullyFlat_coinvariantsι _).injective
    (CommHopfAlgCat.kernelHopfIdeal_coinvariantsι _)
  refine ⟨HopfIdeal.kerOfSurjective q.hom (Hom.surjective_of_comp_eq_id hq), ?_⟩
  rw [Hom.comp_mkQuotient_eq_quotientKerOfSurjectiveIso_inv hq]
  infer_instance

/-- **The unipotent radical has a complement** if the quotient by it is linearly reductive, over a
field of characteristic zero: some closed subgroup of `G`, cut out by a Hopf ideal `J`, is a
complement of `R_u(G)` in the sense of `TauCeti.HopfIdeal.IsComplement`. -/
theorem exists_isComplement_unipotentRadicalDefiningIdeal_of_linearlyReductive
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) :
    letI := (isNormal_unipotentRadicalDefiningIdeal G).isHopfSubalgebra_coinvariants.hopfAlgebra
    linearlyReductiveCommHopfAlgProperty k
        (CommHopfAlgCat.coinvariants (isNormal_unipotentRadicalDefiningIdeal G)) →
      ∃ J : HopfIdeal k G, (unipotentRadicalDefiningIdeal G).IsComplement J := by
  intro hD
  let _ := (isNormal_unipotentRadicalDefiningIdeal G).isHopfSubalgebra_coinvariants.hopfAlgebra
  let ι := CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G)
  obtain ⟨J, hJ⟩ := exists_isIso_coinvariantsι_unipotentRadical_comp_mkQuotient G hD
  refine ⟨J, ?_⟩
  have h := ι.isComplement_kernelHopfIdeal_of_bijective J
    (ConcreteCategory.bijective_of_isIso (ι ≫ CommHopfAlgCat.mkQuotient G.obj J))
  rwa [CommHopfAlgCat.kernelHopfIdeal_coinvariantsι] at h

/-- **Mostow's theorem: Levi subgroups exist in characteristic zero.** A geometrically connected
affine group `G` of finite type over a field of characteristic zero has a Levi subgroup: a closed
subgroup, cut out by a Hopf ideal `J`, that is a complement of the unipotent radical `R_u(G)`.
Unfolding `TauCeti.HopfIdeal.IsComplement`, restriction to this subgroup maps the functions on `G`
invariant under right translation by `R_u(G)` bijectively onto its coordinate ring; over a field
these invariants are the coordinate ring of the reductive quotient `G ⧸ R_u(G)`. The field need
not be algebraically closed, and no smoothness hypothesis appears, as every affine group of finite
type in characteristic zero is smooth. -/
theorem exists_isComplement_unipotentRadicalDefiningIdeal (G : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hconn : geometricallyConnectedCommHopfAlgProperty k G.obj) :
    ∃ J : HopfIdeal k G, (unipotentRadicalDefiningIdeal G).IsComplement J :=
  have : Algebra.Smooth k G :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k G.obj)
  exists_isComplement_unipotentRadicalDefiningIdeal_of_linearlyReductive G
    (reductive_coinvariants_unipotentRadical G hconn).linearlyReductive

end FiniteTypeCommHopfAlgCat

end TauCeti
