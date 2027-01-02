/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.Points
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Adjoint
import TauCeti.Algebra.Bialgebra.Hom.CodRestrictOfInjective
import TauCeti.Algebra.Bialgebra.Hom.Convolution
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# Diagonalizable subgroups of the central pushout

Let `G` be a flat affine group over a commutative ring `R` with a central homomorphism
`ε : D(X) → G`, let `p : Y → X` be a surjective homomorphism of abelian groups, and let
`π : D(M) → G` be a homomorphism through which `ε` factors, given by `q : M → X` on characters. For
example, `D(M)` is a maximal torus of `G` containing the image of `D(X)`. Then `D(M) × D(Y)` maps to
`(G × D(Y)) / D(X)`, and the map factors through the diagonalizable group with character group the
fibre product

```text
M ×_X Y = {(m, y) | q m = p y}.
```

This file constructs the resulting homomorphism `D(M ×_X Y) → (G × D(Y)) / D(X)`. It computes the
homomorphism on points, and describes its weights on the Lie algebra and the action of points of `G`
by conjugation. The fibre product is given by any injective homomorphism `l : L → M × Y` whose range
contains it, so that the lattice `L` can be chosen freely.

## Main definitions

* `TauCeti.DiagonalizableGroup.CentralPushout.ofFiberProduct`: the homomorphism
  `D(L) → (G × D(Y)) / D(X)`.

## Main results

* `TauCeti.DiagonalizableGroup.CentralPushout.mapDomain_ofFiberProduct`: the homomorphism sends the
  restriction to `L` of a character `(s, t)` of `M × Y` to the class of `(π s, t)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.ofFiberProduct_surjective`: if `D(M)` is closed in `G`
  and `L` is the fibre product, then `D(L)` is closed in the quotient.
* `TauCeti.DiagonalizableGroup.CentralPushout.ofFiberProduct_comp_map`: naturality in `G` and
  `D(M)`, for homomorphisms under `D(X)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.ofFiberProduct_comp_toDiagonalizable`: the composite
  with the homomorphism from the quotient to `D(Z)` given by `Z → Y`.
* `TauCeti.DiagonalizableGroup.CentralPushout.conjugatesBy_ofFiberProduct`: if a point of `G`
  normalizes `D(M)` and acts on `M` by `w`, then its image acts on `L` by `w × id`.
* `TauCeti.DiagonalizableGroup.CentralPushout.adjointWeightSpace_ofFiberProduct` and
  `TauCeti.DiagonalizableGroup.CentralPushout.adjointWeightSpace_ofFiberProduct_eq_bot`: the weight
  space of `(m, 1)` on the Lie algebra of the quotient is that of `m` for the composite
  `D(M) → G → (G × D(Y)) / D(X)`, and the other weight spaces vanish.

## References

* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §5.3, for the case `X = ℤ/2`, `Y = ℤ` with `D(M)` a maximal torus.
-/

public section

open CategoryTheory TensorProduct WithConv
open TauCeti.Bialgebra.TensorProduct

namespace TauCeti.DiagonalizableGroup.CentralPushout

variable {R H M Y X L : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
  [CommGroup M] [CommGroup Y] [CommGroup X] [CommGroup L]
  {ε : H →ₐc[R] MonoidAlgebra R X} {p : Y →* X}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) (hp : Function.Surjective p)
  (π : H →ₐc[R] MonoidAlgebra R M) {q : M →* X}
  (hq : (MonoidAlgebra.mapDomainBialgHom R q).comp π = ε)
  {l : L →* M × Y} (hl : Function.Injective l) (hlr : ∀ z : M × Y, q z.1 = p z.2 → z ∈ l.range)

/-- The coordinate map of `D(M) × D(Y) → (G × D(Y)) / D(X)`, `(s, t) ↦ [(π s, t)]`. -/
private noncomputable def prodMap : centralPushout hε hp →ₐc[R] MonoidAlgebra R (M × Y) :=
  ((Bialgebra.mulBialgHom R _).comp (Bialgebra.TensorProduct.map
    ((MonoidAlgebra.mapDomainBialgHom R (.inl M Y)).comp π)
    (MonoidAlgebra.mapDomainBialgHom R (.inr M Y)))).comp (ι hε hp)

private theorem prodMap_ofWeight (y : Y) (h : weightSpace H ε.toCoalgHom (p y)) :
    prodMap hε hp π (ofWeight hε hp y h) =
      MonoidAlgebra.mapDomainBialgHom R (.inl M Y) (π h) * MonoidAlgebra.single (1, y) 1 := by
  simp [prodMap]

include hq hlr in
private theorem prodMap_mem_range (z : centralPushout hε hp) :
    prodMap hε hp π z ∈
      (MonoidAlgebra.mapDomainBialgHom R l : MonoidAlgebra R L →ₐ[R] _).range := by
  suffices h : (⊤ : Submodule R (centralPushout hε hp)) ≤
      (MonoidAlgebra.mapDomainBialgHom R l : MonoidAlgebra R L →ₐ[R] _).range.toSubmodule.comap
        (prodMap hε hp π).toAlgHom.toLinearMap from h (Submodule.mem_top (x := z))
  rw [← iSup_range_ofWeight hε hp, iSup_le_iff]
  rintro y _ ⟨⟨h, hh⟩, rfl⟩
  -- The restriction of `h` to `D(M)` is a combination of characters `m` with `q m = p y`.
  have hπh : π h ∈ ⨆ m ∈ q ⁻¹' {p y}, weightSpace (MonoidAlgebra R M) (.id R _) m := by
    rw [← weightSpace_mapDomainBialgHom_comp, ← BialgHom.toCoalgHom_apply]
    exact coalgHom_apply_mem_weightSpace π.toCoalgHom
      (by rw [← hq, BialgHom.comp_toCoalgHom, CoalgHom.comp_id]) hh
  rw [Submodule.mem_comap]
  refine (prodMap_ofWeight hε hp π y ⟨h, hh⟩).symm ▸ ?_
  dsimp only
  generalize π h = a at hπh
  induction hπh using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, add_mul]; exact add_mem ha hb
  | mem m a ha =>
    by_cases hm : m ∈ q ⁻¹' {p y}
    · rw [iSup_pos hm] at ha
      obtain ⟨n, hn⟩ := hlr (m, y) hm
      have ha' := map_eq_counit_smul_single_of_mem_weightSpace _ ha
      rw [CoalgHom.id_apply] at ha'
      rw [ha']
      exact ⟨Coalgebra.counit (R := R) a • MonoidAlgebra.single n 1, by simp [hn]⟩
    · rw [iSup_neg hm, Submodule.mem_bot] at ha
      simp [ha]

/-- **The homomorphism `D(L) → (G × D(Y)) / D(X)`** given by a homomorphism `π : D(M) → G` that
extends `D(X) → G`. Here `L` is a subgroup of `M × Y` that contains the fibre product of `M` and `Y`
over `X`. On points it sends the restriction to `L` of `(s, t)` to the class of `(π s, t)`
(`mapDomain_ofFiberProduct`). -/
noncomputable def ofFiberProduct : centralPushout hε hp →ₐc[R] MonoidAlgebra R L :=
  (prodMap hε hp π).codRestrictOfInjective (MonoidAlgebra.mapDomainBialgHom R l)
    (MonoidAlgebra.mapDomainBialgHom_injective_of_injective R hl)
    (prodMap_mem_range hε hp π hq hlr)

private theorem mapDomainBialgHom_comp_ofFiberProduct :
    (MonoidAlgebra.mapDomainBialgHom R l).comp (ofFiberProduct hε hp π hq hl hlr) =
      prodMap hε hp π :=
  BialgHom.codRestrictOfInjective_comp ..

/-- The homomorphism `ofFiberProduct` on the coordinate ring, after the inclusion of the characters
`L → M × Y`. -/
@[simp]
theorem mapDomainBialgHom_ofFiberProduct_ofWeight (y : Y) (h : weightSpace H ε.toCoalgHom (p y)) :
    MonoidAlgebra.mapDomainBialgHom R l (ofFiberProduct hε hp π hq hl hlr (ofWeight hε hp y h)) =
      MonoidAlgebra.mapDomainBialgHom R (.inl M Y) (π h) * MonoidAlgebra.single (1, y) 1 := by
  rw [← BialgHom.comp_apply, mapDomainBialgHom_comp_ofFiberProduct, prodMap_ofWeight]

private theorem mapDomainBialgHom_comp_ofFiberProduct_ofWeight {W : Type*} [CommGroup W]
    (g : M × Y →* W) (y : Y) (h : weightSpace H ε.toCoalgHom (p y)) :
    MonoidAlgebra.mapDomainBialgHom R (g.comp l)
        (ofFiberProduct hε hp π hq hl hlr (ofWeight hε hp y h)) =
      MonoidAlgebra.mapDomainBialgHom R (g.comp (.inl M Y)) (π h) *
        MonoidAlgebra.single (g (1, y)) 1 := by
  simp

/-- The composite `D(M) → D(L) → (G × D(Y)) / D(X)` is the composite of `π : D(M) → G` with the
homomorphism from `G`. -/
theorem fst_comp_ofFiberProduct :
    (MonoidAlgebra.mapDomainBialgHom R ((MonoidHom.fst M Y).comp l)).comp
      (ofFiberProduct hε hp π hq hl hlr) = π.comp (inl hε hp) :=
  bialgHom_ext hε hp fun y h ↦ by
    rw [BialgHom.comp_apply, mapDomainBialgHom_comp_ofFiberProduct_ofWeight, MonoidHom.fst_comp_inl]
    simp [← MonoidAlgebra.one_def]

/-- The composite `D(Y) → D(L) → (G × D(Y)) / D(X)` is the homomorphism from `D(Y)`. -/
theorem snd_comp_ofFiberProduct :
    (MonoidAlgebra.mapDomainBialgHom R ((MonoidHom.snd M Y).comp l)).comp
      (ofFiberProduct hε hp π hq hl hlr) = inr hε hp :=
  bialgHom_ext hε hp fun y h ↦ by
    rw [BialgHom.comp_apply, mapDomainBialgHom_comp_ofFiberProduct_ofWeight, MonoidHom.snd_comp_inl,
      BialgHom.toConv_eq_one_iff.mp (TauCeti.MonoidAlgebra.toConv_mapDomainBialgHom_one R)]
    simp [Algebra.algebraMap_eq_smul_one]

/-- The composite of `D(L) → (G × D(Y)) / D(X)` with the homomorphism to `D(Z)` given by `j : Z → Y`
is given by `z ↦ (1, j z)` on characters. -/
theorem ofFiberProduct_comp_toDiagonalizable {Z : Type*} [CommGroup Z] {j : Z →* Y}
    (hj : p.comp j = 1) {v : Z →* L} (hv : l.comp v = (MonoidHom.inr M Y).comp j) :
    (ofFiberProduct hε hp π hq hl hlr).comp (toDiagonalizable hε hp hj) =
      MonoidAlgebra.mapDomainBialgHom R v := by
  refine MonoidAlgebra.bialgHom_ext
    (fun z ↦ MonoidAlgebra.mapDomainBialgHom_injective_of_injective R hl ?_) (by ext)
  have h : l (v z) = (1, j z) := by simpa using DFunLike.congr_fun hv z
  simp [h]

include hq in
/-- **If `D(M)` is a closed subgroup of `G` and `L` is the fibre product of `M` and `Y` over `X`,
then `D(L)` is a closed subgroup of `(G × D(Y)) / D(X)`.** -/
theorem ofFiberProduct_surjective (hπ : Function.Surjective π)
    (hlr' : ∀ n, q (l n).1 = p (l n).2) :
    Function.Surjective (ofFiberProduct hε hp π hq hl hlr) := by
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro ha hb
    exact ⟨a + b, map_add ..⟩
  | single n r =>
    obtain ⟨h, hh, hπh⟩ := π.toCoalgHom.exists_mem_weightSpace_regular_map_eq_single hπ (l n).1
    have hh' : h ∈ weightSpace H ε.toCoalgHom (p (l n).2) := by
      rw [← hlr' n, ← hq]
      exact weightSpace_le_weightSpace_mapDomainBialgHom_comp _ π.toCoalgHom q _ hh
    rw [BialgHom.toCoalgHom_apply] at hπh
    refine ⟨r • ofWeight hε hp (l n).2 ⟨h, hh'⟩,
      MonoidAlgebra.mapDomainBialgHom_injective_of_injective R hl ?_⟩
    simp [hπh]

/-- **Naturality of `D(L) → (G × D(Y)) / D(X)`.** Let `f : G' → G` be a homomorphism under `D(X)`
that restricts to the homomorphism `D(M') → D(M)` given by `m`. Then the homomorphism of quotients
given by `f` restricts to the homomorphism `D(L') → D(L)` given by the restriction `v` of
`m × id`. -/
theorem ofFiberProduct_comp_map {H' M' L' : Type*} [CommRing H'] [HopfAlgebra R H']
    [Module.Flat R H'] [CommGroup M'] [CommGroup L'] {ε' : H' →ₐc[R] MonoidAlgebra R X}
    (hε' : HopfAlgebra.IsCentralPoint (toConv ε'.toAlgHom)) (π' : H' →ₐc[R] MonoidAlgebra R M')
    {q' : M' →* X} (hq' : (MonoidAlgebra.mapDomainBialgHom R q').comp π' = ε')
    {l' : L' →* M' × Y} (hl' : Function.Injective l')
    (hlr' : ∀ z : M' × Y, q' z.1 = p z.2 → z ∈ l'.range)
    {f : H →ₐc[R] H'} (hf : ε'.comp f = ε) {m : M →* M'}
    (hm : π'.comp f = (MonoidAlgebra.mapDomainBialgHom R m).comp π) {v : L →* L'}
    (hv : l'.comp v = (m.prodMap (.id Y)).comp l) :
    (ofFiberProduct hε' hp π' hq' hl' hlr').comp (map hε hε' hp f hf) =
      (MonoidAlgebra.mapDomainBialgHom R v).comp (ofFiberProduct hε hp π hq hl hlr) := by
  refine bialgHom_ext hε hp fun y h ↦
    MonoidAlgebra.mapDomainBialgHom_injective_of_injective R hl' ?_
  have hh : π' (f h) = MonoidAlgebra.mapDomainBialgHom R m (π h) := by
    rw [← BialgHom.comp_apply, hm, BialgHom.comp_apply]
  have hm' : (m.prodMap (.id Y)).comp (.inl M Y) = (MonoidHom.inl M' Y).comp m := by ext <;> simp
  have hr := mapDomainBialgHom_comp_ofFiberProduct_ofWeight hε hp π hq hl hlr
    (m.prodMap (.id Y)) y h
  rw [← hv, hm'] at hr
  simpa [hh] using hr.symm

/-- **The homomorphism `D(L) → (G × D(Y)) / D(X)` on points.** It sends the restriction to `L` of a
character `χ` of `M × Y` to the class of `(π χ₁, χ₂)`, where `χ₁` and `χ₂` are the components of
`χ`. -/
theorem mapDomain_ofFiberProduct {A : Type*} [CommRing A] [Algebra R A]
    (χ : M × Y →* Aˣ) :
    BialgHom.mapDomain (ofFiberProduct hε hp π hq hl hlr) (pointsMulEquiv.symm (χ.comp l)) =
      mk hε hp (BialgHom.mapDomain π (pointsMulEquiv.symm (χ.comp (.inl M Y))),
        χ.comp (.inr M Y)) := by
  rw [← pointsMap_pointsMulEquiv_symm_apply, pointsMap_def, ← MonoidHom.comp_apply,
    ← BialgHom.mapDomain_comp]
  refine points_ext fun y h ↦ ?_
  rw [BialgHom.mapDomain_apply_apply, BialgHom.comp_apply,
    mapDomainBialgHom_ofFiberProduct_ofWeight, map_mul, mk_ofWeight]
  rw [← pointsMap_pointsMulEquiv_symm_apply, pointsMap_def]
  simp [BialgHom.mapDomain_apply]

/-- On points, `D(M) × D(Y) → D(L) → (G × D(Y)) / D(X)` is `(s, t) ↦ [(π s, 1)] [(1, t)]`. -/
private theorem mapDomain_comp_ofFiberProduct {A : Type*} [CommRing A] [Algebra R A]
    (χ : M × Y →* Aˣ) :
    BialgHom.mapDomain ((MonoidAlgebra.mapDomainBialgHom R l).comp
      (ofFiberProduct hε hp π hq hl hlr)) (pointsMulEquiv.symm χ) =
      BialgHom.mapDomain (inl hε hp)
        (BialgHom.mapDomain π (pointsMulEquiv.symm (χ.comp (.inl M Y)))) *
          mk hε hp (1, χ.comp (.inr M Y)) := by
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply, ← pointsMap_def,
    pointsMap_pointsMulEquiv_symm_apply, mapDomain_ofFiberProduct, mapDomain_inl,
    mk_eq_mk_mk_one_mul_mk_one_mk]

/-- **If a point `n` of `G` normalizes `D(M)` and acts on the characters `M` by `w`, then the class
of `(n, 1)` normalizes `D(L)` and acts on the characters by `w × id`.** -/
theorem conjugatesBy_ofFiberProduct {B : Type*} [CommRing B] [Algebra R B]
    {n : WithConv (H →ₐ[R] B)} {w : M →* M} (hn : π.ConjugatesBy n w) {v : L →* L}
    (hv : l.comp v = (w.prodMap (.id Y)).comp l) :
    (ofFiberProduct hε hp π hq hl hlr).ConjugatesBy (BialgHom.mapDomain (inl hε hp) n) v := by
  rw [← BialgHom.conjugatesBy_mapDomainBialgHom_comp_iff hl hv, BialgHom.conjugatesBy_iff]
  intro t
  obtain ⟨χ, rfl⟩ := (pointsMulEquiv (R := R)).symm.surjective t
  have hχ₁ : (χ.comp (w.prodMap (.id Y))).comp (.inl M Y) = (χ.comp (.inl M Y)).comp w := by
    ext; simp
  have hχ₂ : (χ.comp (w.prodMap (.id Y))).comp (.inr M Y) = χ.comp (.inr M Y) := by
    ext; simp
  rw [pointsMap_pointsMulEquiv_symm_apply, mapDomain_comp_ofFiberProduct,
    mapDomain_comp_ofFiberProduct, hχ₁, hχ₂, ← BialgHom.mapDomain_mapValue_apply]
  -- The point `n` carries the component in `D(M)` to its image under `w`, and it commutes with the
  -- component in `D(Y)`, which is central.
  have h : SemiconjBy (AlgHom.mapValue (IsScalarTower.toAlgHom R B (MonoidAlgebra B (M × Y))) n)
      (BialgHom.mapDomain π (pointsMulEquiv.symm (χ.comp (.inl M Y))))
      (BialgHom.mapDomain π (pointsMulEquiv.symm ((χ.comp (.inl M Y)).comp w))) := by
    have := hn.mapValue_mul_mapDomain (IsScalarTower.toAlgHom R B (MonoidAlgebra B (M × Y)))
      (pointsMulEquiv.symm (χ.comp (.inl M Y)))
    rwa [pointsMap_pointsMulEquiv_symm_apply] at this
  exact (h.map (BialgHom.mapDomain (inl hε hp))).mul_right
    ((isCentralPoint_mk_one_mk hε hp (χ.comp (.inr M Y))).commute _).symm

section AdjointWeight

variable [Module.Finite R (Bialgebra.CotangentSpace R (centralPushout hε hp))]
  [Module.Projective R (Bialgebra.CotangentSpace R (centralPushout hε hp))]

private theorem adjointWeightSpace_ofFiberProduct_eq (n : L) :
    Derivation.adjointWeightSpace (ofFiberProduct hε hp π hq hl hlr) n =
      Derivation.adjointWeightSpace
        ((MonoidAlgebra.mapDomainBialgHom R (.inl M Y)).comp (π.comp (inl hε hp))) (l n) := by
  rw [← Derivation.adjointWeightSpace_mapDomainBialgHom_comp_of_injective _ hl]
  refine BialgHom.adjointWeightSpace_eq_of_toConv_eq_mul
    (isCentralPoint_mk_one_mk hε hp ((MonoidAlgebra.of R (M × Y)).toHomUnits.comp (.inr M Y))) ?_ _
  have h := mapDomain_comp_ofFiberProduct hε hp π hq hl hlr (MonoidAlgebra.of R (M × Y)).toHomUnits
  have hid : (pointsMulEquiv (R := R)).symm (MonoidAlgebra.of R (M × Y)).toHomUnits =
      toConv (AlgHom.id R (MonoidAlgebra R (M × Y))) := by
    rw [pointsMulEquiv_symm_apply]; congr 1; ext; simp
  rw [← pointsMap_pointsMulEquiv_symm_apply, hid] at h
  simpa only [BialgHom.mapDomain_apply, pointsMap_apply, ofConv_toConv, AlgHom.id_comp,
    BialgHom.comp_toAlgHom, AlgHom.comp_assoc] using h

/-- **The weight space of `(m, 1)` on the Lie algebra of `(G × D(Y)) / D(X)`** is the weight space
of `m` for the composite of `π : D(M) → G` with the homomorphism from `G`. -/
theorem adjointWeightSpace_ofFiberProduct {n : L} (hn : (l n).2 = 1) :
    Derivation.adjointWeightSpace (ofFiberProduct hε hp π hq hl hlr) n =
      Derivation.adjointWeightSpace (π.comp (inl hε hp)) (l n).1 := by
  have hl₁ : l n = MonoidHom.inl M Y (l n).1 := Prod.ext rfl hn
  rw [adjointWeightSpace_ofFiberProduct_eq, hl₁,
    Derivation.adjointWeightSpace_mapDomainBialgHom_comp_of_injective _
      (Prod.mk_left_injective (1 : Y)), MonoidHom.inl_apply]

/-- A character of `D(L)` that is nontrivial on `D(Y)` is not a weight on the Lie algebra of
`(G × D(Y)) / D(X)`, because `D(Y)` is central. -/
theorem adjointWeightSpace_ofFiberProduct_eq_bot {n : L} (hn : (l n).2 ≠ 1) :
    Derivation.adjointWeightSpace (ofFiberProduct hε hp π hq hl hlr) n = ⊥ := by
  rw [adjointWeightSpace_ofFiberProduct_eq, Derivation.adjointWeightSpace_mapDomainBialgHom_comp]
  exact iSup₂_eq_bot.mpr fun m hm ↦ absurd (congrArg Prod.snd hm).symm hn

end AdjointWeight

end TauCeti.DiagonalizableGroup.CentralPushout
