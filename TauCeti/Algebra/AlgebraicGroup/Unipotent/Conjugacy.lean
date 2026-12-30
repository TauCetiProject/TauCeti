/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.AdditiveKernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.Unipotent.AdditiveCharacter
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Coconnected
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Noetherian
import TauCeti.Algebra.HopfAlgebra.Integral.Sweedler

/-!
# Conjugacy of linearly reductive subgroups modulo a normal unipotent subgroup

Let `G` be an affine group of finite type over a field `k` of characteristic zero, and let `N` be a
normal unipotent closed subgroup of `G`. This file proves that two homomorphisms `u` and `s` from a
linearly reductive group `L` to `G` that agree modulo `N` are conjugate by a rational point of `N`.
Hence, if `N` has a complement in `G`, every linearly reductive closed subgroup of `G` is conjugate
into it by a point of `N(k)`. If the complement `L` is linearly reductive, the complements of `N`
are exactly the conjugates `y L y⁻¹` for `y` in `N(k)`, and they are in bijection with the cosets
`N(k) ⧸ C_N(L)(k)`. The field `k` need not be algebraically closed, and `G` need not be connected.

The proof is by induction on `N`. If `N` is nontrivial, the common kernel `K` of all homomorphisms
`N → 𝔾ₐ` is a smaller subgroup, normal in `G` (`TauCeti.HopfIdeal.IsNormal.additiveKernel`). The
ratio `u s⁻¹` is a crossed homomorphism `L → N`. As `L` is linearly reductive, the functions on `L`
have a normalized invariant integral `∫`. There is a point `y` of `N(k)` with
`x(y) = -∫ x(u s⁻¹)` for every homomorphism `x : N → 𝔾ₐ`
(`TauCeti.unipotentCommHopfAlgProperty.exists_forall_isPrimitiveElem_ofConv_eq`), and integration of
the crossed homomorphism identity shows that `y u y⁻¹` and `s` agree modulo `K`. The induction
hypothesis applies to `K`.

Coordinate rings reverse arrows: a homomorphism `L → G` is a bialgebra homomorphism out of the
coordinate algebra of `G`, regarded as a point of `G` with values in the coordinate algebra of `L`.
Subgroups are cut out by Hopf ideals, and a smaller subgroup has a larger ideal.

## Main declarations

* `TauCeti.exists_conj_eq_of_isLinearlyReductive_of_mul_inv_mem_quotientPointsSubgroup`: two
  homomorphisms from a linearly reductive group that agree modulo `N` are conjugate by a rational
  point of `N`.
* `TauCeti.HopfIdeal.IsComplement.exists_conjugate_le`: linearly reductive subgroups are conjugate
  into a complement of `N`.
* `TauCeti.HopfIdeal.IsComplement.exists_eq_conjugate`: linearly reductive complements of `N` are
  conjugate.
* `TauCeti.HopfIdeal.IsComplement.orbit_eq_setOf_isComplement`: the complements of `N` form one
  orbit of `N(k)`.
* `TauCeti.HopfIdeal.IsComplement.complementsEquiv`: the bijection of the set of complements with
  `N(k) ⧸ C_N(L)(k)`.

## References

* G. D. Mostow, *Fully reducible subgroups of algebraic groups*, Amer. J. Math. 78 (1956), 200–221.
* G. J. McNinch, *Levi decompositions of a linear algebraic group*, Transform. Groups 15 (2010),
  937–964.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

universe u v w

variable {k : Type u} [Field k]

section Step

variable {G : _root_.CommHopfAlgCat.{v} k} {I : HopfIdeal k G}
  {B : Type w} [CommRing B] [Bialgebra k B]

/-- Let `u` and `s` be homomorphisms to `G` that agree modulo the normal subgroup `N`, and let `x`
be a homomorphism `N → 𝔾ₐ` with `x (g n g⁻¹) = ∑ᵢ cᵢ(g) xᵢ(n)`. A left invariant integral `∫`
applied to the crossed homomorphism identity for `u s⁻¹` gives
`∫ x(u s⁻¹) = x(u s⁻¹) + ∑ᵢ cᵢ(s) ∫ xᵢ(u s⁻¹)`. -/
private theorem algebraMap_integral_apply_mul_inv (hI : I.IsNormal) {f : G}
    (hf : _root_.Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient G I).hom f))
    {m : ℕ} {c x : Fin m → G}
    (hconj : ∀ (g : WithConv (G →ₐ[k] B ⊗[k] B)) {n : WithConv (G →ₐ[k] B ⊗[k] B)},
      n ∈ CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k (B ⊗[k] B)) →
        (g * n * g⁻¹).ofConv f = ∑ i, g.ofConv (c i) * n.ofConv (x i))
    {lam : B →ₗ[k] k} (hlam : lam.IsLeftInvariantIntegral) (h1 : lam 1 = 1) (u s : G →ₐc[k] B)
    (h : toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k B)) :
    let a := toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹
    algebraMap k B (lam (a.ofConv f)) =
      a.ofConv f + ∑ i, algebraMap k B (lam (a.ofConv (x i))) * s (c i) := by
  intro a
  have hl := CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup G I
    (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B) h
  have hr := CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup G I
    (Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B) h
  let S := AlgHom.mapValue (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B)
    (toConv s.toAlgHom)
  have hc := (CommHopfAlgCat.quotientPointsSubgroup_normal G I hI _).conj_mem _ hr S
  have hcomul : Coalgebra.comul (R := k) (a.ofConv f) =
      a.ofConv f ⊗ₜ[k] (1 : B) + ∑ i, s (c i) ⊗ₜ[k] a.ofConv (x i) := by
    have h := congr(($(BialgHom.mapValue_comulAlgHom_mul_inv u s)).ofConv f)
    rw [HopfIdeal.convMul_apply_of_isPrimitiveElem hf hl hc, hconj S hr] at h
    simpa only [S, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      Bialgebra.comulAlgHom_apply, BialgHom.coe_toAlgHom, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one] using h
  have h := LinearMap.isLeftInvariantIntegral_iff.mp hlam (a.ofConv f)
  rw [hcomul] at h
  simpa [h1, Algebra.smul_def] using h.symm

/-- One step of the induction in
`exists_conj_eq_of_isLinearlyReductive_of_mul_inv_mem_quotientPointsSubgroup`: after conjugation by
a point of `N`, the homomorphisms `u` and `s` agree modulo the common kernel of the additive
characters of `N`. -/
private theorem exists_conj_mul_inv_mem_additiveKernel [CharZero k] (hI : I.IsNormal)
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G I))
    (hB : Coalgebra.IsLinearlyReductive.{u, w, u} k B) (u s : G →ₐc[k] B)
    (h : toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k B)) :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k k),
      toConv (u.comp (HopfAlgebra.pointConjugationBialgEquiv y).toBialgHom).toAlgHom *
          (toConv s.toAlgHom)⁻¹ ∈
        CommHopfAlgCat.quotientPointsSubgroup G I.additiveKernel (CommAlgCat.of k B) := by
  obtain ⟨lam, ⟨hlam, -, h1⟩, -⟩ :=
    hB.existsUnique_isLeftInvariantIntegral_and_isRightInvariantIntegral_and_map_one
  let S : WithConv (G →ₐ[k] B) := toConv s.toAlgHom
  let a : WithConv (G →ₐ[k] B) := toConv u.toAlgHom * S⁻¹
  -- A rational point `y` of `N` with `x(y) = -∫ x(u s⁻¹)` for every additive character `x` of `N`.
  obtain ⟨a', ha'⟩ := h
  obtain ⟨y', hy'⟩ := unipotentCommHopfAlgProperty.exists_forall_isPrimitiveElem_ofConv_eq hU
    (-(lam ∘ₗ a'.ofConv.toLinearMap).domRestrict _)
  let y : WithConv (G →ₐ[k] k) := CommHopfAlgCat.quotientPointsHom G I (CommAlgCat.of k k) y'
  have hy : y ∈ CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k k) := ⟨y', rfl⟩
  have h : a ∈ CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k B) := ⟨a', ha'⟩
  have hyf {f : G}
      (hf : _root_.Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient G I).hom f)) :
      y.ofConv f = -lam (a.ofConv f) := by
    have haf : a.ofConv f = a'.ofConv ((CommHopfAlgCat.mkQuotient G I).hom f) :=
      congr(($ha').ofConv f).symm.trans
        (CommHopfAlgCat.quotientPointsHom_apply_apply G I (CommAlgCat.of k B) a' f)
    rw [haf]
    exact (CommHopfAlgCat.quotientPointsHom_apply_apply G I (CommAlgCat.of k k) y' f).trans
      (hy' _ hf)
  refine ⟨y, hy, ?_⟩
  let Y : WithConv (G →ₐ[k] B) := AlgHom.mapValue (Algebra.ofId k B) y
  have hY : Y ∈ CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k B) :=
    CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup G I (Algebra.ofId k B) hy
  have hYf {f : G}
      (hf : _root_.Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient G I).hom f)) :
      Y.ofConv f = -algebraMap k B (lam (a.ofConv f)) := by
    simp [Y, AlgHom.mapValue_apply, hyf hf, Algebra.ofId_apply]
  have hc := (CommHopfAlgCat.quotientPointsSubgroup_normal G I hI (CommAlgCat.of k B)).conj_mem
    Y⁻¹ (inv_mem hY) S
  have hz : toConv (u.comp (HopfAlgebra.pointConjugationBialgEquiv y).toBialgHom).toAlgHom * S⁻¹ =
      Y * a * (S * Y⁻¹ * S⁻¹) := by
    simp only [HopfAlgebra.toConv_comp_pointConjugationBialgEquiv, Y, a]
    group
  rw [hz, HopfIdeal.mem_quotientPointsSubgroup_additiveKernel_iff]
  refine ⟨mul_mem (mul_mem hY h) hc, fun f hf ↦ ?_⟩
  obtain ⟨m, c, x, hx, hconj⟩ := hI.exists_conj_apply_eq_sum hf
  rw [HopfIdeal.convMul_apply_of_isPrimitiveElem hf (mul_mem hY h) hc,
    HopfIdeal.convMul_apply_of_isPrimitiveElem hf hY h, hconj S (inv_mem hY), hYf hf,
    algebraMap_integral_apply_mul_inv hI hf hconj hlam h1 u s h]
  simp only [HopfIdeal.convInv_apply_of_isPrimitiveElem (hx _) hY, hYf (hx _), neg_neg]
  simp only [S, a, BialgHom.coe_toAlgHom, mul_comm (s _)]
  ring

end Step

/-- **Conjugacy of homomorphisms from a linearly reductive group.** Let `N` be a normal unipotent
closed subgroup of an affine group `G` of finite type over a field `k` of characteristic zero, and
let `u` and `s` be homomorphisms from a linearly reductive group to `G` that agree modulo `N`. Then
`u` is the conjugate of `s` by a rational point of `N`. -/
theorem exists_conj_eq_of_isLinearlyReductive_of_mul_inv_mem_quotientPointsSubgroup
    [CharZero k] {G : _root_.CommHopfAlgCat.{v} k} [Algebra.FiniteType k G] {I : HopfIdeal k G}
    (hI : I.IsNormal) (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G I))
    {B : Type w} [CommRing B] [Bialgebra k B]
    (hB : Coalgebra.IsLinearlyReductive.{u, w, u} k B) (u s : G →ₐc[k] B)
    (h : toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k B)) :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k k),
      toConv u.toAlgHom = AlgHom.mapValue (Algebra.ofId k B) y * toConv s.toAlgHom *
        (AlgHom.mapValue (Algebra.ofId k B) y)⁻¹ := by
  have : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing k G
  induction I using WellFoundedGT.induction generalizing u with
  | ind I IH =>
  by_cases hne : I = HopfIdeal.augmentation k G
  · refine ⟨1, one_mem _, ?_⟩
    subst hne
    have h1 := CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation G _ h
    rw [map_one, one_mul, inv_one, mul_one]
    exact mul_inv_eq_one.mp h1
  have hlt : I < I.additiveKernel := by
    refine I.le_additiveKernel.lt_of_not_ge fun hle ↦ ?_
    have : Algebra.FiniteType k (G ⧸ I.toIdeal) := inferInstance
    obtain ⟨x, hx, hx0⟩ := unipotentCommHopfAlgProperty.exists_isPrimitiveElem_ne_zero hU
      (mt (HopfIdeal.augmentation_quotient_eq_bot_iff I).mp hne)
    obtain ⟨f, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective G I x
    exact hx0 ((CommHopfAlgCat.mkQuotient_eq_zero_iff G I f).mpr
      (hle (HopfIdeal.mem_additiveKernel_of_isPrimitiveElem hx)))
  obtain ⟨y, hy, hyK⟩ := exists_conj_mul_inv_mem_additiveKernel hI hU hB u s h
  obtain ⟨z, hz, hzeq⟩ := IH _ hlt hI.additiveKernel
    (hU.of_surjective (CommHopfAlgCat.quotientMapOfLe G hlt.le).hom
      (CommHopfAlgCat.quotientMapOfLe_surjective G hlt.le)) _ hyK
  refine ⟨y⁻¹ * z, mul_mem (inv_mem hy)
    (CommHopfAlgCat.quotientPointsSubgroup_antitone G _ hlt.le hz), ?_⟩
  rw [HopfAlgebra.toConv_comp_pointConjugationBialgEquiv, mul_inv_eq_iff_eq_mul,
    ← eq_inv_mul_iff_mul_eq] at hzeq
  rw [hzeq, map_mul, map_inv]
  group

namespace HopfIdeal.IsComplement

variable [CharZero k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {I J J' : HopfIdeal k G}

/-- **Linearly reductive subgroups are conjugate into a complement of a normal unipotent subgroup.**
Let `N` be a normal unipotent closed subgroup of an affine group `G` of finite type over a field `k`
of characteristic zero, and let `L` be a complement of `N`, cut out by `J`. For every linearly
reductive closed subgroup `L'`, cut out by `J'`, there is a rational point `y` of `N` with
`L' ⊆ y L y⁻¹`. -/
theorem exists_conjugate_le (hJ : I.IsComplement J) (hI : I.IsNormal)
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G I))
    (hJ' : linearlyReductiveCommHopfAlgProperty k (CommHopfAlgCat.quotient G J')) :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k k), J.conjugate y ≤ J' :=
  hJ.exists_conjugate_le_of_forall_exists_conj_eq hI fun s h ↦
    exists_conj_eq_of_isLinearlyReductive_of_mul_inv_mem_quotientPointsSubgroup hI hU
      ((linearlyReductiveCommHopfAlgProperty_iff k _).mp hJ') _ s h

/-- **Linearly reductive complements of a normal unipotent subgroup are conjugate.** Let `N` be a
normal unipotent closed subgroup of an affine group of finite type over a field `k` of
characteristic zero. If `L` and `L'` are complements of `N` and `L` is linearly reductive, then
`L' = y L y⁻¹` for some rational point `y` of `N`. -/
theorem exists_eq_conjugate (hJ : I.IsComplement J) (hJ' : I.IsComplement J') (hI : I.IsNormal)
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G I))
    (hL : linearlyReductiveCommHopfAlgProperty k (CommHopfAlgCat.quotient G J)) :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k k), J' = J.conjugate y := by
  obtain ⟨y, hy, hle⟩ := hJ.exists_conjugate_le hI hU
    ((linearlyReductiveCommHopfAlgProperty k).prop_of_iso (hJ.quotientIso hJ' hI) hL)
  exact ⟨y, hy, ((hJ.conjugate hI y).eq_of_le hJ' hle).symm⟩

/-- **The complements of a normal unipotent subgroup form one orbit**: if `L` is a linearly
reductive complement of `N`, then the orbit of `L` under conjugation by `N(k)` is the set of all
complements of `N`. -/
theorem orbit_eq_setOf_isComplement (hJ : I.IsComplement J) (hI : I.IsNormal)
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G I))
    (hL : linearlyReductiveCommHopfAlgProperty k (CommHopfAlgCat.quotient G J)) :
    MulAction.orbit (CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k k)) J =
      {J' | I.IsComplement J'} := by
  ext J'
  constructor
  · rintro ⟨y, rfl⟩
    exact hJ.conjugate hI y
  · intro hJ'
    obtain ⟨y, hy, rfl⟩ := hJ.exists_eq_conjugate hJ' hI hU hL
    exact ⟨⟨y, hy⟩, rfl⟩

/-- **The set of complements of a normal unipotent subgroup.** If `L` is a linearly reductive
complement of `N`, the complements of `N` are in bijection with the cosets in `N(k)` of the group of
rational points of `N` centralizing `L`. The coset of `y` corresponds to `y L y⁻¹`. -/
noncomputable def complementsEquiv (hJ : I.IsComplement J) (hI : I.IsNormal)
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G I))
    (hL : linearlyReductiveCommHopfAlgProperty k (CommHopfAlgCat.quotient G J)) :
    {J' : HopfIdeal k G // I.IsComplement J'} ≃
      CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k k) ⧸
        J.centralizerPoints.subgroupOf
          (CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k k)) :=
  (Equiv.subtypeEquivRight fun J' ↦
    (Set.ext_iff.mp (hJ.orbit_eq_setOf_isComplement hI hU hL) J').symm).trans
    (hI.orbitEquivQuotientCentralizerPoints hJ.sup_eq_augmentation)

/-- The coset of a rational point `y` of `N` corresponds to the complement `y L y⁻¹`. -/
@[simp]
theorem coe_complementsEquiv_symm_mk (hJ : I.IsComplement J) (hI : I.IsNormal)
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G I))
    (hL : linearlyReductiveCommHopfAlgProperty k (CommHopfAlgCat.quotient G J))
    (y : CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k k)) :
    ((hJ.complementsEquiv hI hU hL).symm (QuotientGroup.mk y) : HopfIdeal k G) = J.conjugate y := by
  rw [complementsEquiv, Equiv.symm_trans_apply]
  exact hI.coe_orbitEquivQuotientCentralizerPoints_symm_mk hJ.sup_eq_augmentation y

/-- A complement corresponds to the coset of a rational point `y` of `N` exactly when it is
`y L y⁻¹`. -/
theorem complementsEquiv_eq_mk_iff (hJ : I.IsComplement J) (hI : I.IsNormal)
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G I))
    (hL : linearlyReductiveCommHopfAlgProperty k (CommHopfAlgCat.quotient G J))
    (K : {J' : HopfIdeal k G // I.IsComplement J'})
    (y : CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k k)) :
    hJ.complementsEquiv hI hU hL K = QuotientGroup.mk y ↔ (K : HopfIdeal k G) = J.conjugate y := by
  rw [← Equiv.eq_symm_apply, Subtype.ext_iff, coe_complementsEquiv_symm_mk]

end HopfIdeal.IsComplement

end TauCeti
