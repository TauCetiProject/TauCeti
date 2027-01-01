/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Stability
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Product.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.Product.Homomorphism
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product

/-!
# Complete reducibility descends to the centralizer of a cocharacter

Let `G` be an affine group of finite type over a field `k`, and let `μ` be a cocharacter of `G`,
with centralizer `Z(μ)`. This file proves that a subgroup `Δ` of `Z(μ)(k)` whose image in `G(k)` is
`G`-completely reducible is `Z(μ)`-completely reducible. The group `G` need not be smooth, connected
or reductive, and `k` need not be algebraically closed. If `G` is connected and reductive, then the
`Z(μ)` are the Levi subgroups of the parabolic subgroups of `G`, and this is one direction of a
theorem of Serre.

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

## References

* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003–2004), Astérisque 299 (2005),
  Proposition 3.2.
* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), §§2 and 3.
-/

public section

open WithConv BialgHom TauCeti TauCeti.Cocharacter TensorProduct
open TauCeti.Bialgebra.TensorProduct TauCeti.AffineGroup.Product

universe u

/-! ### Two commuting cocharacters -/

/-- A cocharacter `l` and a central cocharacter `m` both factor through one homomorphism from a
diagonalizable group `D(X)`, namely from the torus `𝔾ₘ × 𝔾ₘ`. -/
private theorem exists_cocharacter_eq_of_isCentralPoint {k L : Type u} [CommRing k] [CommRing L]
    [HopfAlgebra k L] (l m : L →ₐc[k] LaurentPolynomial k)
    (hm : HopfAlgebra.IsCentralPoint (toConv m.toAlgHom)) :
    ∃ (X : Type u) (_ : CommGroup X) (π : L →ₐc[k] MonoidAlgebra k X)
      (ψ ψ' : X →* Multiplicative ℤ), π.cocharacter ψ = l ∧ π.cocharacter ψ' = m := by
  let Z := Multiplicative ℤ
  let e : LaurentPolynomial k →ₐc[k] MonoidAlgebra k Z :=
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom
  have hc := commute_includeLeft_includeRight_of_isCentralPoint_right (e.comp l)
    ((HopfAlgebra.isCentralPoint_bialgEquiv_comp_iff
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ) m).mpr hm)
  let π := (MonoidAlgebra.mapDomainBialgHom k
      (MulEquiv.ulift.symm : Z × Z ≃* ULift.{u} (Z × Z)).toMonoidHom).comp
    ((MonoidAlgebra.prodTensorBialgEquiv (G := Z) (H := Z) k).symm.toBialgHom.comp
      (liftOfCommute _ _ hc))
  have key (f : Z × Z →* Z) (n : L →ₐc[k] LaurentPolynomial k)
      (hn : ((MonoidAlgebra.mapDomainBialgHom k f).comp
        (MonoidAlgebra.prodTensorBialgEquiv (G := Z) (H := Z) k).symm.toBialgHom).comp
          (liftOfCommute _ _ hc) = e.comp n) :
      π.cocharacter (f.comp MulEquiv.ulift.toMonoidHom) = n := by
    have h := π.toMultiplicativeBialgEquiv_comp_cocharacter (f.comp MulEquiv.ulift.toMonoidHom)
    have h' : (MonoidAlgebra.mapDomainBialgHom k (f.comp MulEquiv.ulift.toMonoidHom)).comp π =
        e.comp n := by
      rw [← hn, ← BialgHom.comp_assoc, ← MonoidAlgebra.mapDomainBialgHom_comp, BialgHom.comp_assoc]
      -- `MulEquiv.ulift` and its inverse cancel by definition.
      rfl
    refine BialgHom.ext fun x ↦ (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).injective ?_
    exact DFunLike.congr_fun (h.trans h') x
  exact ⟨_, _, π, (MonoidHom.fst Z Z).comp MulEquiv.ulift.toMonoidHom,
    (MonoidHom.snd Z Z).comp MulEquiv.ulift.toMonoidHom,
    key _ l (by
      rw [MonoidAlgebra.mapDomainBialgHom_fst_comp_prodTensorBialgEquiv_symm,
        projectLeft_comp_liftOfCommute]),
    key _ m (by
      rw [MonoidAlgebra.mapDomainBialgHom_snd_comp_prodTensorBialgEquiv_symm,
        projectRight_comp_liftOfCommute])⟩

/-! ### Conjugation in the centralizer of a cocharacter -/

/-- If a point `p` of `P(m)` conjugates a point `x` of `Z(m)` to a point of `Z(m)`, then so does its
limit, which lies in `Z(m)`, with the same result. -/
private theorem eq_limit_mul_mul_limit_inv {k H : Type*} [CommSemiring k] [CommSemiring H]
    [HopfAlgebra k H] {m : H →ₐc[k] LaurentPolynomial k} {p x y : WithConv (H →ₐ[k] k)}
    (hp : p ∈ parabolic k m) (hx : x ∈ levi k m) (hy : y ∈ levi k m) (h : y = p * x * p⁻¹) :
    y = limit k m ⟨p, hp⟩ * x * (limit k m ⟨p, hp⟩)⁻¹ := by
  have hsub : (⟨y, levi_le_parabolic hy⟩ : parabolic k m) =
      ⟨p, hp⟩ * ⟨x, levi_le_parabolic hx⟩ * ⟨p, hp⟩⁻¹ := Subtype.ext h
  have key := congrArg (limit k m) hsub
  rwa [map_mul, map_mul, map_inv, limit_of_mem_levi hy, limit_of_mem_levi hx] at key

/-- Multiplying a cocharacter by powers of a central one does not change its conjugation action. -/
private theorem conjugate_cocharacter_mul_pow {k L X : Type*} [CommRing k] [CommRing L]
    [HopfAlgebra k L] [CommGroup X] (π : L →ₐc[k] MonoidAlgebra k X) (ψ ψ' : X →* Multiplicative ℤ)
    (h : HopfAlgebra.IsCentralPoint (toConv (π.cocharacter ψ').toAlgHom)) (n : ℕ) :
    conjugate k (π.cocharacter (ψ * ψ' ^ n)) = conjugate k (π.cocharacter ψ) := by
  ext1 g
  have hz (u) : HopfAlgebra.IsCentralPoint
      (pointsHom (LaurentPolynomial k) (π.cocharacter ψ') u) := by
    rw [pointsHom_apply, mapDomain_toConv]
    exact h.mapValue _
  have hc := ((hz (LaurentPolynomial.genericUnit k ^ (n : ℤ))).commute (constPoint k g)).eq
  rw [conjugate_apply, conjugate_apply, genericPoint_eq_pointsHom, genericPoint_eq_pointsHom,
    pointsHom_cocharacter_mul, ← zpow_natCast, cocharacter_pow, pointsHom_powCocharacter,
    mul_assoc (pointsHom _ (π.cocharacter ψ) _), hc]
  group

/-- The limit of a point of `P(l)` depends only on the conjugation action of `l`. -/
private theorem limit_eq_of_conjugate_eq {k L : Type*} [CommSemiring k] [CommSemiring L]
    [HopfAlgebra k L] {l l' : L →ₐc[k] LaurentPolynomial k} (h : conjugate k l' = conjugate k l)
    {g : WithConv (L →ₐ[k] k)} (hg : g ∈ parabolic k l) (hg' : g ∈ parabolic k l') :
    limit k l' ⟨g, hg'⟩ = limit k l ⟨g, hg⟩ :=
  ofConv_injective <| AlgHom.ext fun x ↦ by
    rw [limit_apply_eq_coeff_conjugate, limit_apply_eq_coeff_conjugate, h]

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
  obtain ⟨X, _, π, ψ, ψ', rfl, rfl⟩ := exists_cocharacter_eq_of_isCentralPoint l m hm
  obtain ⟨n, hn⟩ := (π.comp q).exists_forall_parabolicDefiningHopfIdeal_cocharacter_le_mul_pow
    (H := H) ψ ψ'
  replace hn := hn n le_rfl
  rw [← cocharacter_comp, ← cocharacter_comp] at hn
  -- The cocharacter `ν = l mⁿ` has the same conjugation action on `Z(m)` as `l`.
  have hconj := conjugate_cocharacter_mul_pow π ψ ψ' hm n
  set ν := π.cocharacter (ψ * ψ' ^ n) with hν
  set l := π.cocharacter ψ
  set m := π.cocharacter ψ'
  have hpar (g) : g ∈ parabolic k ν ↔ g ∈ parabolic k l := by
    rw [mem_parabolic_iff, mem_parabolic_iff, hconj]
  have hker : (parabolicDefiningHopfIdeal (ν.comp q)).toIdeal ≤
      RingHom.ker (m.comp q).toAlgHom.toRingHom := by
    rw [hν, cocharacter_comp, cocharacter_comp]
    exact ((π.comp q).parabolicDefiningHopfIdeal_cocharacter_le_ker _).trans
      ((π.comp q).ker_le_ker_cocharacter ψ')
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
    exact limit_mem_of_eq_quotientPointsSubgroup (HopfIdeal.isCocharacterStable_of_le_ker hker)
      (quotientPointsSubgroup_parabolicDefiningHopfIdeal _) ⟨p, hpm⟩ hp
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

end Subgroup
