/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
import TauCeti.Algebra.AlgebraicGroup.Center.Functoriality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.FormallySmooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.CentralSeries
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Coconnected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Commutative
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Morphism
import TauCeti.Algebra.AlgebraicGroup.VectorExtension.KernelAction
import TauCeti.Algebra.AlgebraicGroup.VectorExtension.Splitting
import TauCeti.Algebra.Coalgebra.Cocommutative

/-!
# Extensions of linearly reductive groups by unipotent groups split

Let `G` be an affine group of finite type over a field `k` of characteristic zero, and let `N` be a
normal unipotent closed subgroup such that `G ⧸ N` is linearly reductive. Then the quotient
homomorphism `G → G ⧸ N` has a section that is a homomorphism of affine groups. So `N` has a
complement: a closed subgroup of `G` that maps isomorphically onto `G ⧸ N`. The field need not be
algebraically closed, and `G` need not be connected.

The proof is by induction on the dimension of `Lie G`. If `N` is nontrivial, its centre `Z` is
nontrivial, normal in `G`, and a vector group, as the characteristic is zero. The group
`Q = G ⧸ Z` has smaller dimension, so by induction `G ⧸ N` lifts to a closed subgroup `M` of `Q`.
The inverse image of `M` in `G` is an extension of `M` by the vector group `Z`
(`TauCeti.CommHopfAlgCat.isShortExact_quotientMap`), which splits as `M` is linearly reductive
(`TauCeti.CommHopfAlgCat.IsShortExact.exists_comp_eq_id_of_linearlyReductive`).

## Main declarations

* `TauCeti.CommHopfAlgCat.exists_comp_eq_id_of_linearlyReductive_of_unipotent`: a quotient
  homomorphism onto a linearly reductive group with unipotent kernel has a section.
* `TauCeti.HopfIdeal.IsNormal.exists_isComplement_of_linearlyReductive`: a normal unipotent
  subgroup with linearly reductive quotient has a complement.

## References

* G. D. Mostow, *Fully reducible subgroups of algebraic groups*, Amer. J. Math. 78 (1956), 200–221.
* J. S. Milne, *Algebraic Groups* (2017), the proof of Theorem 16.33, pp. 335–336.
* G. J. McNinch, *Levi decompositions of a linear algebraic group*, Transform. Groups 15 (2010),
  §3.1.
-/

public section

open _root_.CommHopfAlgCat

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k] [CharZero k]

namespace CommHopfAlgCat

/-- The inductive step of `exists_comp_eq_id_of_linearlyReductive_of_unipotent`. Let `G → Q` be a
quotient homomorphism with commutative unipotent kernel, and `Q → Spec D` a homomorphism onto a
linearly reductive group that has a section. Then the composite `G → Spec D` has a section. In
coordinates, the two homomorphisms are `π` and `p`, and the section of the second is `s`. -/
private theorem exists_comp_comp_eq_id_of_isCocomm {D Q G : _root_.CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k G] (hD : linearlyReductiveCommHopfAlgProperty k D) {p : D ⟶ Q} {s : Q ⟶ D}
    (hs : p ≫ s = 𝟙 D) (π : Q ⟶ G) (hπ : π.hom.toAlgHom.toRingHom.FaithfullyFlat)
    [Coalgebra.IsCocomm k (quotient G (kernelHopfIdeal π))]
    (hker : unipotentCommHopfAlgProperty k (quotient G (kernelHopfIdeal π))) :
    ∃ q : G ⟶ D, (p ≫ π) ≫ q = 𝟙 D := by
  -- The section identifies `Spec D` with the closed subgroup `M` of `Q` cut out by `J`.
  let J := HopfIdeal.kerOfSurjective s.hom (Hom.surjective_of_comp_eq_id hs)
  let e : quotient Q J ≅ D := Hom.quotientKerOfSurjectiveIso s (Hom.surjective_of_comp_eq_id hs)
  have he : e.inv = p ≫ mkQuotient Q J :=
    (Hom.comp_mkQuotient_eq_quotientKerOfSurjectiveIso_inv hs).symm
  -- The kernel is a vector group, so the inverse image of `M` in `G` is a vector extension of `M`.
  have hE := (isShortExact_quotientMap π hπ J).of_iso e (Iso.refl _)
    (_root_.CommHopfAlgCat.isoMk (HopfAlgebra.symmetricAlgebraPrimitiveBialgEquiv hker).symm)
  let := hE.kernelComodule
  obtain ⟨q, hq⟩ :=
    hE.exists_comp_eq_id_of_linearlyReductive hD hE.conj_eq_endOfPoint_kernelComodule
  refine ⟨mkQuotient G (J.map π.hom) ≫ q, ?_⟩
  simpa [he] using hq

/-- **Extensions of linearly reductive groups by unipotent groups split.** Let `G` be an affine
group of finite type over a field of characteristic zero, and let `G → Spec D` be a quotient
homomorphism onto a linearly reductive group with unipotent kernel, in coordinates an injective
morphism `p : D ⟶ O(G)`. Then it has a section that is a homomorphism of affine groups, in
coordinates a morphism `q` with `p ≫ q = 𝟙 D`. -/
theorem exists_comp_eq_id_of_linearlyReductive_of_unipotent {D G : _root_.CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k G] (hD : linearlyReductiveCommHopfAlgProperty k D) (p : D ⟶ G)
    (hp : Function.Injective p.hom)
    (hker : unipotentCommHopfAlgProperty k (quotient G (kernelHopfIdeal p))) :
    ∃ q : G ⟶ D, p ≫ q = 𝟙 D := by
  induction hn : Module.finrank k (Derivation k G (Bialgebra.CounitAlgebra k G k)) using
    Nat.strong_induction_on generalizing G with | _ n ih
  by_cases hN : kernelHopfIdeal p = HopfIdeal.augmentation k G
  · have := (Hom.isIso_iff_injective_and_kernelHopfIdeal_eq_augmentation p).mpr ⟨hp, hN⟩
    exact ⟨inv p, IsIso.hom_inv_id p⟩
  -- The centre `Z` of the kernel `N` is a normal subgroup of `G`, and nontrivial as `N` is.
  let N := quotient G (kernelHopfIdeal p)
  let r : G ⟶ N := mkQuotient G (kernelHopfIdeal p)
  have hr : Function.Surjective r.hom := mkQuotient_surjective _ _
  let Z := (centerDefiningIdeal N).comapOfSurjective r.hom hr
  have hZnormal : Z.IsNormal := (isNormal_kernelHopfIdeal p).comapOfSurjective_centerDefiningIdeal
  have hZne : Z ≠ HopfIdeal.augmentation k G := by
    rw [← HopfIdeal.comapOfSurjective_augmentation _ hr, Ne,
      HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff]
    exact fun h ↦ hN ((HopfIdeal.augmentation_quotient_eq_bot_iff _).mp
      (hker.centerDefiningIdeal_eq_augmentation_iff.mp h))
  -- It is commutative and unipotent.
  have hle : kernelHopfIdeal p ≤ Z := le_comapOfSurjective_mkQuotient _
  have hZunipotent : unipotentCommHopfAlgProperty k (quotient G Z) :=
    hker.of_surjective (quotientMapOfLe G hle).hom (quotientMapOfLe_surjective _ _)
  let e := r.quotientIsoOfSurjective hr (centerDefiningIdeal N)
  have hZcocomm : Coalgebra.IsCocomm k (quotient G Z) :=
    have := (isCentral_centerDefiningIdeal N).isCocomm_quotient
    TauCeti.Coalgebra.IsCocomm.of_surjective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).2
  -- The quotient `π : G → Q` by `Z` is faithfully flat with kernel `Z`.
  let _ := hZnormal.isHopfSubalgebra_coinvariants.hopfAlgebra
  let π : coinvariants hZnormal ⟶ G := coinvariantsι hZnormal
  have hπ : π.hom.toAlgHom.toRingHom.FaithfullyFlat := faithfullyFlat_coinvariantsι hZnormal
  have hkerπ : kernelHopfIdeal π = Z := kernelHopfIdeal_coinvariantsι hZnormal
  have : Algebra.FiniteType k (coinvariants hZnormal) := hZnormal.finiteType_coinvariants
  rw [← hkerπ] at hZne hZunipotent hZcocomm
  -- The kernel is smooth and connected, so `Lie Q` has smaller dimension than `Lie G`.
  have hsmooth := HopfAlgebra.smooth_of_charZero k (G ⧸ (kernelHopfIdeal π).toIdeal)
  have hconnected := smoothUnipotentCommHopfAlgProperty.geometricallyConnected
    (H := FiniteTypeCommHopfAlgCat.of k (G ⧸ (kernelHopfIdeal π).toIdeal))
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mpr ⟨hsmooth, hZunipotent⟩)
  have hlt := finrank_lie_lt_of_kernelHopfIdeal_ne_augmentation π hπ hsmooth hconnected hZne
  -- Factor `p = p₁ ≫ π`. The kernel of `Q → Spec D` is `N ⧸ Z`, a quotient of `N`.
  obtain ⟨p₁, hp₁, -⟩ :=
    (existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat π p hπ).mpr
      (hle.trans_eq hkerπ.symm)
  rw [← hp₁] at hker hp ⊢
  have hker₁ := hker.of_injective _ (quotientMap_property_of_eq_map
    RingHom.FaithfullyFlat.isStableUnderBaseChange (kernelHopfIdeal p₁) _ π
    (kernelHopfIdeal_comp p₁ π) hπ).injective
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp] at hp
  obtain ⟨s, hs⟩ := ih _ (hn ▸ hlt) p₁ hp.of_comp hker₁ rfl
  exact exists_comp_comp_eq_id_of_isCocomm hD hs π hπ hZunipotent

end CommHopfAlgCat

namespace HopfIdeal

/-- **A normal unipotent subgroup with linearly reductive quotient has a complement.** Let `G` be an
affine group of finite type over a field of characteristic zero, and let `N` be a normal closed
subgroup, cut out by `I`. If `N` is unipotent and `G ⧸ N` is linearly reductive, then some closed
subgroup of `G` maps isomorphically onto `G ⧸ N`. -/
theorem IsNormal.exists_isComplement_of_linearlyReductive {G : _root_.CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k G] {I : HopfIdeal k G} (hI : I.IsNormal)
    (hN : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G I)) :
    letI := hI.isHopfSubalgebra_coinvariants.hopfAlgebra
    linearlyReductiveCommHopfAlgProperty k (CommHopfAlgCat.coinvariants hI) →
      ∃ J : HopfIdeal k G, I.IsComplement J := by
  intro hD
  let _ := hI.isHopfSubalgebra_coinvariants.hopfAlgebra
  have hker := CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hI
  obtain ⟨q, hq⟩ := CommHopfAlgCat.exists_comp_eq_id_of_linearlyReductive_of_unipotent hD
    (CommHopfAlgCat.coinvariantsι hI) (CommHopfAlgCat.faithfullyFlat_coinvariantsι hI).injective
    (hker.symm ▸ hN)
  -- The image of the section is the complement.
  have hsurj := Hom.surjective_of_comp_eq_id hq
  have h := (CommHopfAlgCat.coinvariantsι hI).isComplement_kernelHopfIdeal_of_leftInverse
    q.hom.toAlgHom.toRingHom (fun x ↦ by simpa using congr($(hq).hom x))
    (kerOfSurjective_toIdeal _ hsurj).symm
  rw [hker] at h
  exact ⟨_, h⟩

end HopfIdeal

end TauCeti
