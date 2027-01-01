/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Intersection
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.Product.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.Coalgebra.Cocommutative

/-!
# Complete reducibility descends to the centralizer of a torus

Let `G` be an affine group of finite type over a field `k`, and let `μ` be a cocharacter of `G`,
with centralizer `Z(μ)`. This file proves that a subgroup `Δ` of `Z(μ)(k)` whose image in `G(k)` is
`G`-completely reducible is `Z(μ)`-completely reducible. The group `G` need not be smooth, connected
or reductive, and `k` need not be algebraically closed. If `G` is connected and reductive, then the
`Z(μ)` are the Levi subgroups of the parabolic subgroups of `G`, and this is one direction of a
theorem of Serre. The same holds for the centralizer of a split torus instead of `μ`, because that
is the centralizer of one cocharacter of the torus, as one sees for a closed embedding of `G` in
some `GLₙ`.

## Proof

Let `λ` be a cocharacter of `Z(μ)` with `Δ ≤ P(λ)`. Since `μ` is central in `Z(μ)`, it commutes with
`λ`, and `ν = λ μⁿ` is a cocharacter of `Z(μ)` with the same conjugation action on `Z(μ)` as `λ`.
For large `n`, the parabolic subgroup `P_G(ν)` of `G` lies in `P_G(μ)`. It contains `Δ`, so complete
reducibility gives `p` in `P_G(ν)(k)` such that conjugation by `p` is the limit map of `ν` on `Δ`.
Both `Δ` and its limit lie in `Z(μ)`. Hence `p` can be replaced by its limit along `μ`, which is a
point of `Z(μ)` and lies in `P(λ)`.

## Main results

* `Subgroup.IsGCompletelyReducible.of_map_of_isCentralPoint`: the statement for a closed subgroup of
  `G` that contains `Z(μ)(k)` and in which `μ` is central.
* `Subgroup.IsGCompletelyReducible.of_map_levi`: the statement for `Z(μ)`.
* `Subgroup.IsGCompletelyReducible.comap_centralizer`: the statement for the centralizer of a split
  torus.

## References

* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003–2004), Astérisque 299 (2005),
  Proposition 3.2.
* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), §§2 and 3.
-/

public section

open WithConv BialgHom TauCeti TauCeti.Cocharacter TauCeti.AffineGroup.Product

universe u

namespace Subgroup

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- Let `L → G` be a closed subgroup and let `m` be a central cocharacter of `L`. Suppose that
`L(k)` contains every rational point of the centralizer of `m` in `G`. Then a subgroup of `L(k)`
with `G`-completely reducible image is `L`-completely reducible. See `of_map_levi` for the case of
the centralizer `Z(m)` itself. -/
theorem IsGCompletelyReducible.of_map_of_isCentralPoint {L : Type u} [CommRing L] [HopfAlgebra k L]
    {q : H →ₐc[k] L} (hq : Function.Surjective q) {m : L →ₐc[k] LaurentPolynomial k}
    (hm : HopfAlgebra.IsCentralPoint (toConv m.toAlgHom))
    (hmq : levi k (m.comp q) ≤ (mapDomain (A := k) q).range)
    {Δ : Subgroup (WithConv (L →ₐ[k] k))} (h : IsGCompletelyReducible (Δ.map (mapDomain q))) :
    IsGCompletelyReducible Δ := by
  rw [isGCompletelyReducible_iff_exists_limit_eq_conj] at h ⊢
  intro l hl
  obtain ⟨X, _, π, ψ, ψ', rfl, rfl⟩ := exists_cocharacter_eq_of_commute l m
    (commute_includeLeft_includeRight_of_isCentralPoint_right l hm)
  obtain ⟨n, hn⟩ := (π.comp q).exists_forall_parabolicDefiningHopfIdeal_cocharacter_le_mul_pow
    (H := H) ψ ψ'
  replace hn := hn n le_rfl
  rw [← cocharacter_comp, ← cocharacter_comp] at hn
  -- The cocharacter `ν = l mⁿ` has the same conjugation action on `Z(m)` as `l`.
  have hconj : conjugate k (π.cocharacter (ψ * ψ' ^ n)) = conjugate k (π.cocharacter ψ) := by
    clear hn
    induction n with
    | zero => rw [pow_zero, mul_one]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, π.conjugate_cocharacter_mul_of_isCentralPoint k _ hm, ih]
  set ν := π.cocharacter (ψ * ψ' ^ n) with hν
  set l := π.cocharacter ψ
  set m := π.cocharacter ψ'
  have hpar (g) : g ∈ parabolic k ν ↔ g ∈ parabolic k l := by
    rw [mem_parabolic_iff, mem_parabolic_iff, hconj]
  have hker : (leviDefiningHopfIdeal (m.comp q)).toIdeal ≤
      RingHom.ker (ν.comp q).toAlgHom.toRingHom := by
    rw [hν, cocharacter_comp, cocharacter_comp]
    exact ((π.comp q).leviDefiningHopfIdeal_cocharacter_le_ker _).trans
      ((π.comp q).ker_le_ker_cocharacter _)
  have hΔ : Δ.map (mapDomain q) ≤ parabolic k (ν.comp q) := by
    rintro _ ⟨x, hx, rfl⟩
    exact mapDomain_mem_parabolic q ν ((hpar x).mpr (hl hx))
  obtain ⟨p, hp, hpΔ⟩ := h (ν.comp q) hΔ
  have hpm : p ∈ parabolic k (m.comp q) := by
    rw [mem_parabolic_iff_toIdeal_le_ker] at hp ⊢
    exact (HopfIdeal.toIdeal_le_toIdeal.mpr hn).trans hp
  -- The limit of `p` under `m` is a point `r` of `Z(m)` in `P(l)`.
  obtain ⟨r, hr⟩ := hmq (limit_mem_levi ⟨p, hpm⟩)
  have hrP : r ∈ parabolic k l := by
    rw [← hpar, mem_parabolic_iff_of_surjective q hq, hr]
    exact limit_mem_parabolic_of_le_ker hker ⟨p, hpm⟩ hp
  have hlevi (x : WithConv (L →ₐ[k] k)) : mapDomain q x ∈ levi k (m.comp q) :=
    mapDomain_mem_levi q m <| m.mem_levi_iff_toIdeal_le_ker x |>.mpr <| by
      rw [m.leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint.mpr hm, HopfIdeal.bot_toIdeal]
      exact bot_le
  refine ⟨r, hrP, fun x hx ↦ mapDomain_injective_of_surjective (A := k) q hq ?_⟩
  have hx' := hpΔ _ ⟨x, hx, rfl⟩
  rw [← mapDomain_limit q ν ⟨x, (hpar x).mpr (hl hx)⟩,
    limit_eq_of_conjugate_eq hconj (hl hx) ((hpar x).mpr (hl hx))] at hx'
  rw [map_mul, map_mul, map_inv, hr]
  exact eq_limit_mul_mul_limit_inv hpm (hlevi x) (hlevi _) hx'

/-- **Complete reducibility descends to the centralizer of a cocharacter.** Let `m` be a cocharacter
of `G`. If a subgroup of `Z(m)(k)` has `G`-completely reducible image, then it is
`Z(m)`-completely reducible. -/
theorem IsGCompletelyReducible.of_map_levi {m : H →ₐc[k] LaurentPolynomial k}
    {Δ : Subgroup (WithConv (H ⧸ (leviDefiningHopfIdeal m).toIdeal →ₐ[k] k))}
    (h : IsGCompletelyReducible (H := H) (Δ.map (mapDomain
      (Bialgebra.Quotient.mkBialgHom (leviDefiningHopfIdeal m).toIdeal)))) :
    IsGCompletelyReducible Δ := by
  let q := Bialgebra.Quotient.mkBialgHom (R := k) (leviDefiningHopfIdeal m).toIdeal
  have hq : Function.Surjective q := Bialgebra.Quotient.mkBialgHom_surjective _
  refine h.of_map_of_isCentralPoint (m := m.leviCocharacter) hq ?_ fun g hg ↦ ?_
  · rw [← leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint,
      leviDefiningHopfIdeal_eq_map_of_surjective q hq, HopfIdeal.map_eq_bot_iff_le_ker _ _ hq,
      HopfIdeal.kerOfSurjective_mkBialgHom, leviCocharacter_comp_mkBialgHom]
  · rw [leviCocharacter_comp_mkBialgHom, mem_levi_iff_toIdeal_le_ker] at hg
    exact (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff _).mpr hg

/-- **Complete reducibility descends to the centralizer of a split torus.** Let `Γ` be completely
reducible in `G`, and let `T → G` be a homomorphism from a split torus whose centralizer contains
`Γ`. Then `Γ` is completely reducible in the centralizer of `T`. -/
theorem IsGCompletelyReducible.comap_centralizer {C : Type*} [CommRing C] [Bialgebra k C]
    {r : ℕ}
    (e : C ≃ₐc[k] MonoidAlgebra k (SplitTorus.characterGroup (ULift.{u} (Fin r))))
    {π : H →ₐc[k] C} {Γ : Subgroup (WithConv (H →ₐ[k] k))} (h : IsGCompletelyReducible Γ)
    (hΓ : Γ ≤ (mapDomain (A := k)
      (Bialgebra.Quotient.mkBialgHom (R := k) (centralizerHopfIdeal π).toIdeal)).range) :
    IsGCompletelyReducible (H := H ⧸ (centralizerHopfIdeal π).toIdeal) (Γ.comap (mapDomain
      (Bialgebra.Quotient.mkBialgHom (centralizerHopfIdeal π).toIdeal))) := by
  have : Coalgebra.IsCocomm k C :=
    TauCeti.Coalgebra.IsCocomm.of_surjective e.symm.toBialgHom e.symm.surjective
  -- Embed `G` in some `GLₙ`. A regular cocharacter of `T` there has the same centralizer as `T`.
  obtain ⟨n, φ, hφ⟩ :=
    Comodule.exists_bialgHom_coordinateHopfAlgebra_surjective (k := k) (H := H)
  obtain ⟨ψ, hψ⟩ :=
    ((e.toBialgHom.comp π).comp φ).exists_forall_nontrivialAdjointWeights_pairing_ne_zero
  refine .of_map_of_isCentralPoint (m := (e.toBialgHom.comp (toCentralizer π)).cocharacter ψ)
    (Bialgebra.Quotient.mkBialgHom_surjective _) ?_ (fun g hg ↦ ?_)
    (by rwa [Subgroup.map_comap_eq_self hΓ])
  · rw [← cocharacter_id_comp, ← BialgHom.comp_assoc]
    exact π.isCentralPoint_toCentralizer.bialgHom_comp _
  · rw [cocharacter_comp, BialgHom.comp_assoc, toCentralizer_comp_mkBialgHom] at hg
    have hg' := mapDomain_mem_levi φ _ hg
    rw [cocharacter_comp, mem_levi_iff_toIdeal_le_ker,
      leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal hψ, BialgHom.comp_assoc,
      centralizerHopfIdeal_comp_eq_of_isPure _ e.toBialgHom
        e.toAlgEquiv.toLinearEquiv.isPure] at hg'
    exact (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff _).mpr
      ((centralizerHopfIdeal_comp_le_ker_iff φ hφ π g).mp hg')

end Subgroup
