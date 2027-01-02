/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Grassmannian.Basic
public import TauCeti.AlgebraicGeometry.LocalModel.Drinfeld.Eisenstein
public import TauCeti.Topology.PureDimension
import TauCeti.AlgebraicGeometry.Grassmannian.BaseChange
import TauCeti.AlgebraicGeometry.LocalModel.Drinfeld.Splitting
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.GenericFiber
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.SpecialFiber
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic
import TauCeti.RingTheory.Etale.Torsor.GeometricFiber

/-!
# The geometric fibres of the Drinfeld local model

Let `O' / O` be a finite étale torsor under a cyclic group of order `n` with generator `g`, and let
`D` be the order `O' ⊕ O' Π ⊕ ⋯ ⊕ O' Π ^ (n - 1)` with `Π c = g(c) Π` and `Π ^ n = π`. This file
describes the fibres of the Drinfeld local model of `D` (`TauCeti.AlgebraicGeometry.drinfeldDatum`).
For the ring of integers `O` of a nonarchimedean local field, its unramified extension `O'` of
degree `n` and a uniformizer `π`, they are as follows.

* Where `π` is a unit, over an `O`-algebra `K` which receives an `O`-algebra map from `O'`, for
  instance a separably closed field, the fibre is the projective space `ℙ^{n-1}` over `K`, the
  Grassmannian of quotients of rank one of `K ^ n`.
* Where `π` is zero, the fibre over a domain `K` which receives an `O`-algebra map from `O'` has
  `n` irreducible components, and the fibre over every field `K` is pure of dimension `n - 1`.

So the geometric generic fibre and the geometric special fibre of the Drinfeld local model have the
same dimension `n - 1`, and the geometric special fibre has `n` irreducible components. The same
holds for the Eisenstein model (`TauCeti.AlgebraicGeometry.eisensteinModel`), which is a base change
of the Drinfeld local model.

Over a `K` which receives a map from `O'` the fibre is a fibre of the incidence scheme of the
complete periodic lattice chain in `O' ^ n`, in quotient rank one
(`TauCeti.AlgebraicGeometry.isPullback_drinfeldSplittingHom`), whose fibres are described in
`TauCeti.AlgebraicGeometry.LocalModel.StandardChain.SpecialFiber` and
`TauCeti.AlgebraicGeometry.LocalModel.StandardChain.GenericFiber`. Without such a map the number of
components can be smaller: for `n = 2` and the residue field `K` of `O`, the two components of the
geometric special fibre are exchanged by the Frobenius, so the special fibre itself is irreducible.
This example is not formalized here.

## Main results

All names are in the namespace `TauCeti.AlgebraicGeometry`.

* `nonempty_genericFiber_drinfeldDatum_scheme_iso_grassmannian`: over an `O`-algebra `K` which
  receives an `O`-algebra map from `O'`, where `π` is a unit, the fibre is the Grassmannian of
  quotients of rank one of `K ^ n`.
* `ncard_irreducibleComponents_of_isPullback_drinfeldDatum_scheme`: a fibre over a domain in which
  `π` is zero and which receives an `O`-algebra map from `O'` has `n` irreducible components.
* `isPureDimensional_of_isPullback_drinfeldDatum_scheme`: a fibre over a field in which `π` is zero
  is pure of dimension `n - 1`.
* `nonempty_genericFiber_drinfeldDatum_scheme_iso_grassmannian_of_isSepClosed` and
  `ncard_irreducibleComponents_pullback_drinfeldDatum_scheme_hom`: the case of a separably closed
  field.
* `nonempty_genericFiber_eisensteinModel_iso_grassmannian_of_isSepClosed`,
  `ncard_irreducibleComponents_pullback_eisensteinModel_hom` and
  `isPureDimensional_pullback_eisensteinModel_hom`: the same for the Eisenstein model.

## References

* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), Lemma 5.1 and Corollaries 5.2 and 5.4 of
  [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2), for the fibres of the Drinfeld local
  model and of the Eisenstein model.
* P. Scholze, J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207 (2020), §21.7.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {O O' D : Type u} [CommRing O] [CommRing O'] [Algebra O O'] [Ring D] [Algebra O D]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G O'] [SMulCommClass G O O']
  [Algebra.IsFiniteEtaleTorsor G O O'] {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
  {π : O} {n : ℕ} (hn : orderOf g = n)
  (h : CyclicAlgebraPresentation (MulSemiringAction.toAlgHom O O' g) π n D)
  {κ : Type*} [Fintype κ] {b : κ → O'} (hb : Submodule.span O (Set.range b) = ⊤)
  [Module.Finite O O'] [Module.Projective O O']

include hg hn hb

/-- Over an `O`-algebra `K` with an `O`-algebra map from `O'`, a fibre of the Drinfeld local model
is a fibre of the incidence scheme of the complete chain over `O'`, for an `O'`-algebra structure on
`K` compatible with the one over `O`. -/
private theorem exists_isPullback_standardChainScheme {K : Type u} [CommRing K] [Algebra O K]
    (hK : Nonempty (O' →ₐ[O] K)) {Y : Scheme.{u}} {f : Y ⟶ (drinfeldDatum h b).scheme.left}
    {q : Y ⟶ Spec (.of K)}
    (hY : IsPullback f q (drinfeldDatum h b).scheme.hom (Spec.algebraMap O K)) :
    ∃ (_ : NeZero n) (_ : Algebra O' K) (_ : IsScalarTower O O' K)
      (f' : Y ⟶ (standardChainScheme O' (algebraMap O O' π) 1 (id : Fin n → Fin n)).left),
      IsPullback f' q (standardChainScheme O' (algebraMap O O' π) 1 (id : Fin n → Fin n)).hom
        (Spec.algebraMap O' K) := by
  obtain ⟨φ⟩ := hK
  let _ : Algebra O' K := φ.toAlgebra
  have : IsScalarTower O O' K := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : NeZero n := ⟨hn ▸ (orderOf_pos g).ne'⟩
  rw [← Spec.algebraMap_comp_algebraMap O O' K] at hY
  exact ⟨inferInstance, _, inferInstance, _,
    hY.of_right' (isPullback_drinfeldSplittingHom hg hn h hb)⟩

/-! ### The fibres where `π` is a unit -/

/-- **The fibres of the Drinfeld local model where `π` is a unit are projective spaces once `O'`
splits.** Over an `O`-algebra `K` in which `π` is a unit and which receives an `O`-algebra map from
`O'`, the Drinfeld local model becomes the Grassmannian of quotients of rank one of `K ^ n`, the
projective space `ℙ^{n-1}` over `K`. -/
theorem nonempty_genericFiber_drinfeldDatum_scheme_iso_grassmannian {K : Type u} [CommRing K]
    [Algebra O K] (hK : Nonempty (O' →ₐ[O] K)) (hπ : IsUnit (algebraMap O K π)) :
    Nonempty (genericFiber O K (drinfeldDatum h b).scheme.hom ≅
      Over.mk (Module.Grassmannian.toSpec K (Fin n → K) 1)) := by
  obtain ⟨_, _, _, f', hf'⟩ := exists_isPullback_standardChainScheme hg hn h hb hK
    (.of_hasPullback (drinfeldDatum h b).scheme.hom (Spec.algebraMap O K))
  have hπ' : IsUnit (algebraMap O' K (algebraMap O O' π)) := by
    rwa [← IsScalarTower.algebraMap_apply]
  -- the projection to the first lattice is stated for a nonempty chain
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  have := isIso_pullback_map_standardChainProjection (algebraMap O O' π)
    (id : Fin (m + 1) → Fin (m + 1)) hπ' 1
  -- the Grassmannian of `K ^ n` is the base change of the one of `O' ^ n`
  have hG :=
    ((IsBaseChange.linearMap O' K).finitePow (Fin (m + 1))).isPullback_grassmannianSchemeHom 1
  exact ⟨Over.isoMk (g := (Over.pullback (Spec.algebraMap O' K)).obj
      (standardChainScheme O' (algebraMap O O' π) 1 id)) hf'.isoPullback hf'.isoPullback_hom_snd ≪≫
    asIso ((Over.pullback (Spec.algebraMap O' K)).map
      (standardChainProjection O' (algebraMap O O' π) id 1)) ≪≫
    Over.isoMk hG.isoPullback.symm (by simp)⟩

/-- **The geometric generic fibre of the Drinfeld local model is a projective space.** Over a
separably closed field `K` in which `π` is not zero, the Drinfeld local model becomes the
Grassmannian of quotients of rank one of `K ^ n`, the projective space `ℙ^{n-1}` over `K`. -/
theorem nonempty_genericFiber_drinfeldDatum_scheme_iso_grassmannian_of_isSepClosed {K : Type u}
    [Field K] [IsSepClosed K] [Algebra O K] (hπ : algebraMap O K π ≠ 0) :
    Nonempty (genericFiber O K (drinfeldDatum h b).scheme.hom ≅
      Over.mk (Module.Grassmannian.toSpec K (Fin n → K) 1)) :=
  nonempty_genericFiber_drinfeldDatum_scheme_iso_grassmannian hg hn h hb
    (Algebra.IsFiniteEtaleTorsor.nonempty_algHom G K) hπ.isUnit

/-! ### The fibres where `π` is zero -/

section Domain

variable {K : Type u} [CommRing K] [IsDomain K] [Algebra O K] (hK : Nonempty (O' →ₐ[O] K))
  (hπ : algebraMap O K π = 0) {Y : Scheme.{u}} {f : Y ⟶ (drinfeldDatum h b).scheme.left}
  {q : Y ⟶ Spec (.of K)}
  (hY : IsPullback f q (drinfeldDatum h b).scheme.hom (Spec.algebraMap O K))
include hK hπ hY

/-- **The number of components of a fibre of the Drinfeld local model where `π` is zero.** Over
a domain `K` in which `π` is zero and which receives an `O`-algebra map from `O'`, the fibre has
`n` irreducible components. -/
theorem ncard_irreducibleComponents_of_isPullback_drinfeldDatum_scheme :
    (irreducibleComponents Y).ncard = n := by
  obtain ⟨_, _, _, f', hf'⟩ := exists_isPullback_standardChainScheme hg hn h hb hK hY
  exact ncard_irreducibleComponents_of_isPullback_standardChainScheme_one
    (by rwa [← IsScalarTower.algebraMap_apply]) hf' strictMono_id

end Domain

/-- **The dimension of a fibre of the Drinfeld local model where `π` is zero.** Over a field `K`
in which `π` is zero, every irreducible component of the fibre has dimension `n - 1`. No map from
`O'` to `K` is needed, because pure dimension can be checked after the extension of `K` to an
algebraic closure. -/
theorem isPureDimensional_of_isPullback_drinfeldDatum_scheme {K : Type u} [Field K] [Algebra O K]
    (hπ : algebraMap O K π = 0) {Y : Scheme.{u}} {f : Y ⟶ (drinfeldDatum h b).scheme.left}
    {q : Y ⟶ Spec (.of K)}
    (hY : IsPullback f q (drinfeldDatum h b).scheme.hom (Spec.algebraMap O K)) :
    IsPureDimensional (n - 1) Y := by
  let L := AlgebraicClosure K
  have hYL : IsPullback (pullback.fst q (Spec.algebraMap K L) ≫ f)
      (pullback.snd q (Spec.algebraMap K L)) (drinfeldDatum h b).scheme.hom
      (Spec.algebraMap O L) := by
    rw [← Spec.algebraMap_comp_algebraMap O K L]
    exact (IsPullback.of_hasPullback _ _).paste_horiz hY
  obtain ⟨_, _, _, f', hf'⟩ := exists_isPullback_standardChainScheme hg hn h hb
    (Algebra.IsFiniteEtaleTorsor.nonempty_algHom G L) hYL
  have hπ' : algebraMap O' L (algebraMap O O' π) = 0 := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply O K L, hπ, map_zero]
  have := h.moduleFinite
  have : LocallyOfFiniteType q := MorphismProperty.of_isPullback hY inferInstance
  exact (isPureDimensional_pullback_Spec_map_iff_of_field q).mp
    (isPureDimensional_of_isPullback_standardChainScheme_one hπ' hf' strictMono_id)

/-- **The geometric special fibre of the Drinfeld local model has `n` irreducible components.**
This holds over every separably closed field `K` in which `π` is zero. -/
theorem ncard_irreducibleComponents_pullback_drinfeldDatum_scheme_hom {K : Type u} [Field K]
    [IsSepClosed K] [Algebra O K] (hπ : algebraMap O K π = 0) :
    (irreducibleComponents
      (pullback (drinfeldDatum h b).scheme.hom (Spec.algebraMap O K) : Scheme.{u})).ncard = n :=
  ncard_irreducibleComponents_of_isPullback_drinfeldDatum_scheme hg hn h hb
    (Algebra.IsFiniteEtaleTorsor.nonempty_algHom G K) hπ (.of_hasPullback _ _)

/-! ### The Eisenstein model -/

section Eisenstein

variable (R : Type u) [CommRing R] [Algebra O R] {K : Type u} [Field K] [IsSepClosed K]
  [Algebra R K]

/-- **The geometric generic fibre of the Eisenstein model is a projective space.** Over a
separably closed field `K` over `R` in which `π` is not zero, the Eisenstein model becomes the
Grassmannian of quotients of rank one of `K ^ n`, the projective space `ℙ^{n-1}` over `K`. -/
theorem nonempty_genericFiber_eisensteinModel_iso_grassmannian_of_isSepClosed
    (hπ : algebraMap R K (algebraMap O R π) ≠ 0) :
    Nonempty (genericFiber R K (eisensteinModel R h b).hom ≅
      Over.mk (Module.Grassmannian.toSpec K (Fin n → K) 1)) := by
  let _ : Algebra O K := Algebra.restrictScalars O R K
  have : IsScalarTower O R K := IsScalarTower.restrictScalars O R K
  rw [← IsScalarTower.algebraMap_apply] at hπ
  obtain ⟨e⟩ :=
    nonempty_genericFiber_drinfeldDatum_scheme_iso_grassmannian_of_isSepClosed hg hn h hb hπ
  have hY := (drinfeldDatum h b).isPullback_fst_comp_baseChangeHom R K
  exact ⟨Over.isoMk (g := genericFiber O K (drinfeldDatum h b).scheme.hom) hY.isoPullback
    hY.isoPullback_hom_snd ≪≫ e⟩

/-- **The geometric special fibre of the Eisenstein model has `n` irreducible components.** This
holds over every separably closed field `K` over `R` in which `π` is zero. -/
theorem ncard_irreducibleComponents_pullback_eisensteinModel_hom
    (hπ : algebraMap R K (algebraMap O R π) = 0) :
    (irreducibleComponents
      (pullback (eisensteinModel R h b).hom (Spec.algebraMap R K) : Scheme.{u})).ncard = n := by
  let _ : Algebra O K := Algebra.restrictScalars O R K
  have : IsScalarTower O R K := IsScalarTower.restrictScalars O R K
  rw [← IsScalarTower.algebraMap_apply] at hπ
  exact ncard_irreducibleComponents_of_isPullback_drinfeldDatum_scheme hg hn h hb
    (Algebra.IsFiniteEtaleTorsor.nonempty_algHom G K) hπ
    ((drinfeldDatum h b).isPullback_fst_comp_baseChangeHom R K)

omit [IsSepClosed K] in
/-- **The special fibre of the Eisenstein model is pure of dimension `n - 1`.** This holds over
every field `K` over `R` in which `π` is zero. -/
theorem isPureDimensional_pullback_eisensteinModel_hom
    (hπ : algebraMap R K (algebraMap O R π) = 0) :
    IsPureDimensional (n - 1)
      (pullback (eisensteinModel R h b).hom (Spec.algebraMap R K) : Scheme.{u}) := by
  let _ : Algebra O K := Algebra.restrictScalars O R K
  have : IsScalarTower O R K := IsScalarTower.restrictScalars O R K
  rw [← IsScalarTower.algebraMap_apply] at hπ
  exact isPureDimensional_of_isPullback_drinfeldDatum_scheme hg hn h hb hπ
    ((drinfeldDatum h b).isPullback_fst_comp_baseChangeHom R K)

end Eisenstein

end TauCeti.AlgebraicGeometry
