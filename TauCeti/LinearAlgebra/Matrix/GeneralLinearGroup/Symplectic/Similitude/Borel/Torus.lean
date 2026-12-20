/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.Basic

/-!
# The diagonal torus of the symplectic similitude group

A diagonal matrix `diag(t)` with entries `t_j` indexed by `l ⊕ l` is a symplectic similitude for
the standard alternating form exactly when the products `t_{inl i} t_{inr i}` do not depend on
`i`; their common value is the multiplier. The **diagonal torus** `T(R)` of `GSp(l ⊕ l, R)` is
therefore recorded, in coordinates, as the subgroup `TauCeti.GSp.torus l Rˣ` of `l ⊕ l → Rˣ`.
For a nonempty `l` with `g` elements it is the split torus `(Rˣ)^g × Rˣ`
(`TauCeti.GSp.torusEquiv`), of rank `g + 1`.

The torus is the Levi quotient of the Borel subgroup: the diagonal of the elements of the Borel
subgroup (`TauCeti.GSp.borelDiag`) takes values in it, and the diagonal similitudes
(`TauCeti.GSp.ofTorus`) split this map, so the diagonal maps the Borel subgroup onto the torus
(`TauCeti.GSp.range_borelDiag`). It is the target of the character that cuts out the pro-unipotent
radical of an Iwahori level subgroup.

## Main definitions

* `TauCeti.GSp.torus`: the tuples `t : l ⊕ l → G` with `t_{inl i} t_{inr i}` independent of `i`,
  for a commutative group `G`.
* `TauCeti.GSp.torusEquiv`: for nonempty `l`, the isomorphism with `(l → G) × G` recording the
  `t_{inl i}` and the common product.
* `TauCeti.GSp.ofTorus`: the diagonal similitude `diag(t)`, a homomorphism into the Borel subgroup.

## Main results

* `TauCeti.GSp.map_compLeft_torus`: a surjective homomorphism of groups maps the torus onto the
  torus.
* `TauCeti.GSp.natCard_torus`: the torus has `|G| ^ (g + 1)` elements.
* `TauCeti.GSp.borelDiag_ofTorus`, `TauCeti.GSp.range_borelDiag`: the diagonal similitudes split
  the diagonal of the Borel subgroup, whose range is the torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.e and §24.6 (split tori, Borel subgroups and the
  symplectic group).
-/

public section

open Matrix

namespace TauCeti

namespace GSp

/-! ### The torus in coordinates -/

section Torus

variable (l G : Type*) [CommGroup G]

/-- The **diagonal torus of `GSp(l ⊕ l)`** in coordinates: the tuples `t : l ⊕ l → G` for which
the products `t_{inl i} t_{inr i}` do not depend on `i`. For `G = Rˣ` these are the diagonals of
the diagonal similitudes over `R` (`TauCeti.GSp.range_borelDiag`). -/
def torus : Subgroup (l ⊕ l → G) where
  carrier := {t | ∀ i j, t (Sum.inl i) * t (Sum.inr i) = t (Sum.inl j) * t (Sum.inr j)}
  mul_mem' {a b} ha hb i j := by
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm, ha i j, hb i j, mul_mul_mul_comm]
  one_mem' _ _ := rfl
  inv_mem' {a} ha i j := by
    simp only [Pi.inv_apply, ← mul_inv, ha i j]

variable {l G}

/-- **Membership in the torus**: the products `t_{inl i} t_{inr i}` agree. -/
@[simp]
theorem mem_torus_iff {t : l ⊕ l → G} :
    t ∈ torus l G ↔
      ∀ i j, t (Sum.inl i) * t (Sum.inr i) = t (Sum.inl j) * t (Sum.inr j) :=
  Iff.rfl

/-- **A surjective homomorphism maps the torus onto the torus.** -/
theorem map_compLeft_torus {H : Type*} [CommGroup H] {φ : G →* H}
    (hφ : Function.Surjective φ) : (torus l G).map (φ.compLeft (l ⊕ l)) = torus l H := by
  refine le_antisymm ?_ fun t ht ↦ ?_
  · rintro _ ⟨t, ht, rfl⟩ i j
    simp only [MonoidHom.compLeft_apply, Function.comp_apply, ← map_mul, ht i j]
  obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty l
  · exact ⟨1, one_mem _, funext fun x ↦ isEmptyElim (α := l ⊕ l) x⟩
  -- Lift the `t_{inl i}` and the common product `ν`, and put `ν / u_i` at `inr i`.
  choose u hu using fun i ↦ hφ (t (Sum.inl i))
  obtain ⟨ν, hν⟩ := hφ (t (Sum.inl i₀) * t (Sum.inr i₀))
  refine ⟨Sum.elim u fun i ↦ ν / u i, fun i j ↦ by simp, funext fun x ↦ ?_⟩
  rcases x with i | i
  · simp [hu]
  · simp only [MonoidHom.compLeft_apply, Function.comp_apply, Sum.elim_inr, map_div, hν, hu,
      ht i₀ i]
    exact mul_div_cancel_left _ _

variable (l G) [Nonempty l]

/-- For nonempty `l`, the **torus is the split torus `(l → G) × G`**: a tuple corresponds to its
entries `t_{inl i}` and the common product `t_{inl i} t_{inr i}`, from which the entries
`t_{inr i}` are recovered. -/
noncomputable def torusEquiv : torus l G ≃* (l → G) × G where
  toFun t := (fun i ↦ (t : l ⊕ l → G) (Sum.inl i),
    (t : l ⊕ l → G) (Sum.inl (Classical.arbitrary l)) *
      (t : l ⊕ l → G) (Sum.inr (Classical.arbitrary l)))
  invFun x := ⟨Sum.elim x.1 fun i ↦ x.2 / x.1 i, fun i j ↦ by simp⟩
  left_inv t := by
    ext (i | i)
    · rfl
    · simp [t.property (Classical.arbitrary l) i]
  right_inv x := by simp
  map_mul' t s := by
    simp only [Subgroup.coe_mul, Pi.mul_apply, Prod.mk_mul_mk, Prod.mk.injEq]
    exact ⟨rfl, mul_mul_mul_comm _ _ _ _⟩

variable {l G}

/-- The first component of `TauCeti.GSp.torusEquiv` records the entries `t_{inl i}`. -/
@[simp]
theorem torusEquiv_apply_fst (t : torus l G) (i : l) :
    (torusEquiv l G t).1 i = (t : l ⊕ l → G) (Sum.inl i) :=
  (rfl)

/-- The second component of `TauCeti.GSp.torusEquiv` is the common product
`t_{inl i} t_{inr i}`, for any `i`. -/
theorem torusEquiv_apply_snd (t : torus l G) (i : l) :
    (torusEquiv l G t).2 = (t : l ⊕ l → G) (Sum.inl i) * (t : l ⊕ l → G) (Sum.inr i) :=
  t.property _ i

/-- The inverse of `TauCeti.GSp.torusEquiv` puts `u_i` at `inl i` and `ν / u_i` at `inr i`. -/
@[simp]
theorem coe_torusEquiv_symm_apply (x : (l → G) × G) :
    ((torusEquiv l G).symm x : l ⊕ l → G) = Sum.elim x.1 fun i ↦ x.2 / x.1 i :=
  (rfl)

variable (l G) in
/-- **The torus has `|G| ^ (g + 1)` elements**, `g` the number of elements of `l` (both sides
being `0` when `G` is infinite). -/
theorem natCard_torus [Fintype l] : Nat.card (torus l G) = Nat.card G ^ (Fintype.card l + 1) := by
  rw [Nat.card_congr (torusEquiv l G).toEquiv, Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := l), pow_succ]

end Torus

/-! ### Diagonal similitudes -/

section Diagonal

variable {l R : Type*} [Fintype l] [LinearOrder l] [CommRing R]

/-- The diagonal matrix `diag(t)` scales `J` by `t_{inl i} t_{inr i}`, for `t` in the torus and any
`i`. -/
private theorem diagonal_mul_J_mul_transpose {t : l ⊕ l → Rˣ} (ht : t ∈ torus l Rˣ) (i : l) :
    diagonal (fun j ↦ (t j : R)) * J l R * (diagonal fun j ↦ (t j : R))ᵀ =
      ((t (Sum.inl i) * t (Sum.inr i) : Rˣ) : R) • J l R := by
  ext (a | a) (b | b)
  · simp [J, diagonal_mul, mul_diagonal]
  · by_cases hab : a = b
    · subst hab
      simp [J, diagonal_mul, mul_diagonal, ← Units.val_mul, ht a i, mul_comm]
    · simp [J, diagonal_mul, mul_diagonal, hab]
  · by_cases hab : a = b
    · subst hab
      simp [J, diagonal_mul, mul_diagonal, ← Units.val_mul, ← ht a i, mul_comm]
    · simp [J, diagonal_mul, mul_diagonal, hab]
  · simp [J, diagonal_mul, mul_diagonal]

/-- The diagonal matrix `diag(t)` is a similitude for `t` in the torus. -/
private theorem diagonal_mem_GSp {t : l ⊕ l → Rˣ} (ht : t ∈ torus l Rˣ) :
    GeneralLinearGroup.diagonal t ∈ GSp l R := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty l
  · exact GSp.mem_iff.2 ⟨1, Subsingleton.elim _ _⟩
  exact GSp.mem_iff.2 ⟨t (Sum.inl i) * t (Sum.inr i), by
    simpa using diagonal_mul_J_mul_transpose ht i⟩

variable (l R) in
/-- The **diagonal similitude** `diag(t)` of an element `t` of the torus, as a homomorphism into
the Borel subgroup. It splits the diagonal `TauCeti.GSp.borelDiag`
(`TauCeti.GSp.borelDiag_ofTorus`). -/
noncomputable def ofTorus : torus l Rˣ →* borel l R :=
  (((GeneralLinearGroup.diagonal (n := l ⊕ l) (R := R)).comp (torus l Rˣ).subtype).codRestrict
    (GSp l R) fun t ↦ diagonal_mem_GSp t.property).codRestrict (borel l R) fun t ↦
      mem_borel_iff_blockTriangular.2 fun a b hab ↦ by
        have hab' : a ≠ b := by
          rintro rfl
          exact lt_irrefl _ hab
        simp [MonoidHom.codRestrict_apply, hab']

/-- The underlying matrix of `TauCeti.GSp.ofTorus t` is the diagonal matrix `diag(t)`. -/
@[simp]
theorem coe_ofTorus (t : torus l Rˣ) :
    (((ofTorus l R t : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      diagonal fun j ↦ ((t : l ⊕ l → Rˣ) j : R) :=
  (rfl)

/-- The multiplier of the diagonal similitude `diag(t)` is `t_{inl i} t_{inr i}`, for any `i`. -/
theorem multiplier_ofTorus [Nonempty l] (t : torus l Rˣ) (i : l) :
    multiplier l R (ofTorus l R t) = (t : l ⊕ l → Rˣ) (Sum.inl i) * (t : l ⊕ l → Rˣ) (Sum.inr i) :=
  multiplier_eq_iff.2 (by simpa using diagonal_mul_J_mul_transpose t.property i)

/-- **The diagonal similitudes split the diagonal of the Borel subgroup**: the diagonal of `diag(t)`
is `t`. -/
@[simp]
theorem borelDiag_ofTorus (t : torus l Rˣ) : borelDiag l R (ofTorus l R t) = t := by
  ext j
  simp

/-- The diagonal of an element of the Borel subgroup lies in the torus: if `γ = (A B; 0 D)` with `A`
upper triangular, then `A Dᵀ` is the scalar matrix of the multiplier, and its diagonal entries are
the products `A_{ii} D_{ii}`, since `D` is lower triangular. -/
theorem borelDiag_mem_torus (b : borel l R) : borelDiag l R b ∈ torus l Rˣ := by
  obtain _ | _ := isEmpty_or_nonempty l
  · exact fun i ↦ isEmptyElim i
  have hb := mem_borel_iff_blockTriangular.1 b.property
  have hAD :=
    toBlocks₁₁_mul_transpose_toBlocks₂₂_of_toBlocks₂₁_eq_zero (mem_borel_iff.1 b.property).2
  -- The diagonal entry of `A Dᵀ` at `i` is `A_{ii} D_{ii}`.
  have hdiag (i : l) : (((b : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)
      (Sum.inl i) (Sum.inl i) *
        (((b : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) (Sum.inr i) (Sum.inr i) =
      multiplier l R b := by
    have h := congrFun (congrFun hAD i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp)] at h
    · simpa [toBlocks₁₁, toBlocks₂₂] using h
    rcases lt_or_gt_of_ne hk with hk | hk
    · simp [toBlocks₁₁, hb (flagRank_inl_lt_inl_iff.2 hk)]
    · simp [toBlocks₂₂, hb (flagRank_inr_lt_inr_iff.2 hk)]
  intro i j
  ext
  simp [hdiag]

/-- **The diagonal maps the Borel subgroup onto the torus.** -/
theorem range_borelDiag : (borelDiag l R).range = torus l Rˣ := by
  refine le_antisymm ?_ fun t ht ↦ ⟨ofTorus l R ⟨t, ht⟩, by simp⟩
  rintro _ ⟨b, rfl⟩
  exact borelDiag_mem_torus b

end Diagonal

end GSp

end TauCeti
