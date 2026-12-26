/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Breaking
public import TauCeti.LinearAlgebra.Orientation.LinearMapSign

/-!
# Signs of linear maps splitting off a line

Let `K` be a linearly ordered field, with its standard orientation `[K]`. This file computes
signs `Orientation.linearMapSign` of isomorphisms onto a product `K × Q` with a line in front.

* **The kernel line.** Let `l : E → K` and `G : E → F` be linear maps such that
  `(l, G) : E → K × F` is an isomorphism. Then `ker G` is a line, on which `l` does not vanish.
  Oriented by `E` and `F`, subspace first (`Orientation.shortExactLeft`), it is oriented by the sign
  of `ε l`, where `ε` is the sign of `(l, G)`
  (`Orientation.basis_orientation_eq_shortExactLeft_ker_iff_linearMapSign_mul_pos`).
* **A line split off one factor of a product.** Let `e = (e₁, e₂) : E → K × Q`. On `E × F` the line
  comes out in front, `(v, w) ↦ (e₁ v, (e₂ v, w))`, with the sign of `e`
  (`Orientation.linearMapSign_fst_comp_prod_prodMap_id`). On `F × E` it has to move past `F`:
  `(w, v) ↦ (e₁ v, (w, e₂ v))` has `(-1) ^ dim F` times the sign of `e`
  (`Orientation.linearMapSign_snd_comp_prod_id_prodMap`).
* **A line split off before a second isomorphism.** For isomorphisms `A = (A₁, A₂) : P → K × R` and
  `B : K × R → Q`, the map `(μ, v) ↦ (A₁ v, B (μ, A₂ v))` has minus the product of the signs of `A`
  and `B`, since the two lines `K` are exchanged
  (`Orientation.linearMapSign_fst_comp_prod_comp_prodMap_snd_comp`).

In Morse theory `e` and `A` are comparison maps of trajectories, whose first component is the
derivative of the Morse function, and the other factors come from the unbroken edges of a flow tree.
The signs `(-1) ^ dim F` are the Koszul signs of the differential of a tensor product.
-/

public section

open Function Module

namespace Orientation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {E F Q R P : Type*} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
  [AddCommGroup Q] [Module K Q] [AddCommGroup R] [Module K R] [AddCommGroup P] [Module K P]
  [FiniteDimensional K E] [FiniteDimensional K F] [FiniteDimensional K Q] [FiniteDimensional K R]
  [FiniteDimensional K P] {m n c : ℕ}

/-- **The kernel line of the second component of an isomorphism onto `K × F`.** Let
`(l, G) : E → K × F` be an isomorphism. Orient the line `ker G` by orientations `oE` of `E` and `oF`
of `F`, subspace first. A basis `b` of `ker G` is positive exactly when the sign of `(l, G)`, from
`oE` to `[K][oF]`, times `l (b 0)` is positive. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_linearMapSign_mul_pos {l : E →ₗ[K] K}
    {G : E →ₗ[K] F} (hlG : Bijective (l.prod G)) (hG : Surjective G)
    (hk : finrank K (LinearMap.ker G) = 1) (hc : finrank K F = c)
    (oE : Orientation K E (Fin (1 + c))) (oF : Orientation K F (Fin c))
    (b : Basis (Fin 1) K (LinearMap.ker G)) :
    b.orientation = shortExactLeft (LinearMap.ker G).subtype_injective
        (LinearMap.exact_subtype_ker_map G) hG hk hc oE oF ↔
      0 < (oE.linearMapSign ((Basis.singleton (Fin 1) K).orientation.prod oF (finrank_self K) hc)
        (l.prod G) : K) * l (b 0) := by
  obtain ⟨u, hu, hmap⟩ := exists_linearMapSign_eq_and_map_eq (o := oE)
    (o' := (Basis.singleton (Fin 1) K).orientation.prod oF (finrank_self K) hc)
    (by rw [Fintype.card_fin, finrank_prod, finrank_self, hc]) hlG
  rw [basis_orientation_eq_shortExactLeft_ker_snd_comp_iff (LinearEquiv.ofBijective _ hlG)
    (fun _ ↦ rfl) hG hk hc oE oF hmap b, hu]
  simp

omit [FiniteDimensional K E] [FiniteDimensional K F] [FiniteDimensional K Q] in
/-- **The sign of a composite, with recast index types.** The sign is multiplicative under
composition (`Orientation.linearMapSign_comp`) also when the three orientations are indexed by
`Fin m`, `Fin n` and `Fin c` with `m = n = c` only propositionally, and are recast to match. -/
theorem linearMapSign_reindex_finCongr_comp (o : Orientation K E (Fin m))
    (o' : Orientation K F (Fin n)) (o'' : Orientation K Q (Fin c)) (hF : finrank K F = n)
    (hm : m = c) (hn : n = m) (hc : c = n) {L : E →ₗ[K] F} {L' : F →ₗ[K] Q}
    (hL' : Bijective L') :
    (reindex K _ (finCongr hm) o).linearMapSign o'' (L' ∘ₗ L) =
      o.linearMapSign (reindex K _ (finCongr hn) o') L *
        o'.linearMapSign (reindex K _ (finCongr hc) o'') L' := by
  subst hm hn
  simp only [finCongr_refl, reindex_refl, Equiv.refl_apply]
  exact linearMapSign_comp ((Fintype.card_fin _).trans hF.symm) hL'

/-- **A line split off the first factor of a product.** For `e = (e₁, e₂) : E → K × Q`, the map
`(v, w) ↦ (e₁ v, (e₂ v, w))` from `E × F` to `K × (Q × F)` has the sign of `e`, for the product
orientations. -/
theorem linearMapSign_fst_comp_prod_prodMap_id (o : Orientation K E (Fin m))
    (q : Orientation K Q (Fin c)) (p : Orientation K F (Fin n)) (hE : finrank K E = m)
    (hQ : finrank K Q = c) (hF : finrank K F = n) (hm : 1 + c = m) (e : E →ₗ[K] K × Q) :
    (o.prod p hE hF).linearMapSign (reindex K _ (finCongr (by omega : 1 + (c + n) = m + n))
        ((Basis.singleton (Fin 1) K).orientation.prod (q.prod p hQ hF) (finrank_self K)
          (by rw [finrank_prod, hQ, hF])))
        ((LinearMap.fst K K Q ∘ₗ e ∘ₗ LinearMap.fst K E F).prod
          ((LinearMap.snd K K Q ∘ₗ e).prodMap LinearMap.id)) =
      o.linearMapSign (reindex K _ (finCongr hm)
        ((Basis.singleton (Fin 1) K).orientation.prod q (finrank_self K) hQ)) e := by
  subst hm
  have h := linearMapSign_prodAssoc_comp (o.prod p hE hF) (Basis.singleton (Fin 1) K).orientation q
    p (finrank_self K) hQ hF (by omega) (e.prodMap LinearMap.id)
  rw [finCongr_refl, reindex_refl, Equiv.refl_apply, linearMapSign_prodMap _ _ _ _ _ _ _ hF,
    linearMapSign_id, mul_one] at h
  rw [finCongr_refl, reindex_refl, Equiv.refl_apply, ← h]
  -- The two maps agree by the componentwise definition of the reassociation.
  rfl

/-- **A line split off the second factor of a product.** For `e = (e₁, e₂) : E → K × Q`, the map
`(w, v) ↦ (e₁ v, (w, e₂ v))` from `F × E` to `K × (F × Q)` has `(-1) ^ dim F` times the sign of
`e`, for the product orientations: the line `K` moves past `F`. -/
theorem linearMapSign_snd_comp_prod_id_prodMap (o : Orientation K E (Fin m))
    (q : Orientation K Q (Fin c)) (p : Orientation K F (Fin n)) (hE : finrank K E = m)
    (hQ : finrank K Q = c) (hF : finrank K F = n) (hm : 1 + c = m) (e : E →ₗ[K] K × Q) :
    (p.prod o hF hE).linearMapSign (reindex K _ (finCongr (by omega : 1 + (n + c) = n + m))
        ((Basis.singleton (Fin 1) K).orientation.prod (p.prod q hF hQ) (finrank_self K)
          (by rw [finrank_prod, hF, hQ])))
        ((LinearMap.fst K K Q ∘ₗ e ∘ₗ LinearMap.snd K F E).prod
          (LinearMap.id.prodMap (LinearMap.snd K K Q ∘ₗ e))) =
      (-1) ^ n * o.linearMapSign (reindex K _ (finCongr hm)
        ((Basis.singleton (Fin 1) K).orientation.prod q (finrank_self K) hQ)) e := by
  subst hm
  rw [finCongr_refl (n := 1 + c), reindex_refl, Equiv.refl_apply]
  -- The exchange `F × (K × Q) ≃ K × (F × Q)`, of sign `(-1) ^ n`.
  set σ := ((LinearEquiv.prodAssoc K F K Q).symm.trans
    ((LinearEquiv.prodComm K F K).prodCongr (LinearEquiv.refl K Q))).trans
    (LinearEquiv.prodAssoc K K F Q)
  have hσ := linearMapSign_eq_of_map_eq (o' := reindex K _ (finCongr (by omega))
      ((Basis.singleton (Fin 1) K).orientation.prod (p.prod q hF hQ) (finrank_self K)
        (by rw [finrank_prod, hF, hQ]))) (L := σ.toLinearMap) (u := (-1) ^ n) σ (fun _ ↦ rfl)
    ((map_prodAssoc_symm_trans_prodComm_prod p (Basis.singleton (Fin 1) K).orientation q hF
      (finrank_self K) hQ).trans (by simp))
  have h := linearMapSign_comp (o := p.prod o hF hE)
    (o' := p.prod ((Basis.singleton (Fin 1) K).orientation.prod q (finrank_self K) hQ) hF
      (by rw [finrank_prod, finrank_self, hQ]))
    (o'' := reindex K _ (finCongr (by omega))
      ((Basis.singleton (Fin 1) K).orientation.prod (p.prod q hF hQ) (finrank_self K)
        (by rw [finrank_prod, hF, hQ])))
    (L := LinearMap.id.prodMap e) (by simp [hF, hQ]) σ.bijective
  rw [linearMapSign_prodMap _ _ _ _ hF hE hF, linearMapSign_id, one_mul, hσ, mul_comm] at h
  rw [show ((-1) ^ n : ℤ) = (((-1) ^ n : ℤˣ) : ℤ) by simp, ← h]
  -- The two maps agree by the componentwise definition of the exchange.
  rfl

/-- **A line split off before a second isomorphism.** For linear maps `A = (A₁, A₂) : P → K × R` and
`B : K × R → Q`, with `B` an isomorphism, the map `(μ, v) ↦ (A₁ v, B (μ, A₂ v))` from `K × P` to
`K × Q` has minus the product of the signs of `A` and `B`: it exchanges the two lines `K`. -/
theorem linearMapSign_fst_comp_prod_comp_prodMap_snd_comp (op : Orientation K P (Fin m))
    (or : Orientation K R (Fin c)) (oq : Orientation K Q (Fin n)) (hP : finrank K P = m)
    (hR : finrank K R = c) (hQ : finrank K Q = n) (hm : 1 + c = m) (hn : n = 1 + c)
    (A : P →ₗ[K] K × R) {B : K × R →ₗ[K] Q} (hB : Bijective B) :
    (reindex K _ (finCongr (by omega : 1 + m = 1 + n))
        ((Basis.singleton (Fin 1) K).orientation.prod op (finrank_self K) hP)).linearMapSign
        ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hQ)
        ((LinearMap.fst K K R ∘ₗ A ∘ₗ LinearMap.snd K K P).prod
          (B ∘ₗ LinearMap.id.prodMap (LinearMap.snd K K R ∘ₗ A))) =
      -(op.linearMapSign (reindex K _ (finCongr hm)
          ((Basis.singleton (Fin 1) K).orientation.prod or (finrank_self K) hR)) A *
        ((Basis.singleton (Fin 1) K).orientation.prod or (finrank_self K) hR).linearMapSign
          (reindex K _ (finCongr hn) oq) B) := by
  subst hm hn
  have hA := linearMapSign_snd_comp_prod_id_prodMap op or (Basis.singleton (Fin 1) K).orientation hP
    hR (finrank_self K) rfl A
  simp only [finCongr_refl, reindex_refl, Equiv.refl_apply, pow_one, neg_one_mul] at hA ⊢
  have h := linearMapSign_comp
    (o := (Basis.singleton (Fin 1) K).orientation.prod op (finrank_self K) hP)
    (o' := (Basis.singleton (Fin 1) K).orientation.prod
      ((Basis.singleton (Fin 1) K).orientation.prod or (finrank_self K) hR) (finrank_self K)
      (by rw [finrank_prod, finrank_self, hR]))
    (o'' := (Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hQ)
    (L := (LinearMap.fst K K R ∘ₗ A ∘ₗ LinearMap.snd K K P).prod
      (LinearMap.id.prodMap (LinearMap.snd K K R ∘ₗ A)))
    (L' := LinearMap.id.prodMap B) (by simp [hR]) (Prod.map_bijective.2 ⟨bijective_id, hB⟩)
  rw [hA, linearMapSign_prodMap _ _ _ _ _ _ _ hQ, linearMapSign_id, one_mul, neg_mul] at h
  rw [← h]
  -- The two maps agree componentwise.
  rfl

end Orientation
