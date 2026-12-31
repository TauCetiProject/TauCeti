/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.ScalarConjugation
public import TauCeti.GroupTheory.SemidirectProduct

/-!
# Decent points of an affine group

Let `L` be an algebra over `E` with an automorphism `σ`, let `π` be a unit of `L`, and let
`G = Spec H` be an affine group over `E`. In the motivating case `E` is a nonarchimedean local
field, `L` is the completion of its maximal unramified extension, `σ` is the Frobenius and `π` is a
uniformizer of `E`. The automorphism `σ` acts on `G(L)` by `AlgHom.mapValue σ`.

A point `b ∈ G(L)` is **decent** of period `r > 0`, with cocharacter `l` of `G_L`, if `σ ^ r` fixes
`l` and

`b σ(b) ⋯ σ^(r-1)(b) = l(π)`,

with exactly `r` factors on the left. In the semidirect product `G(L) ⋊ ⟨σ⟩` the equation reads
`(b σ) ^ r = l(π) σ ^ r` (`TauCeti.isDecentPoint_iff_pow_eq`).

If `L` is a field, then on every finite-dimensional representation the weights of `l` divided by `r`
form a tuple of Newton slopes of `b σ` (`TauCeti.IsDecentPoint.exists_hasNewtonSlopes`, in
`TauCeti.Algebra.AlgebraicGroup.DecentPoint.Newton.Slopes`). In the motivating case the slopes are
determined by `b`, and `l` is `r` times the Newton point `ν` of `b`. So there the existence of `l`
contains the integrality of `r ν`. For arbitrary `σ` and `π` the slopes need not be unique, and `l`
is only the cocharacter that occurs in the equation.

In the motivating case the Newton point of a decent `b` is defined over the subfield of `L` fixed by
`σ ^ r`, so the condition that `σ ^ r` fixes `l` holds for `l = r ν`. It cannot be left out of a
definition that takes `l` as data. For `G = GL₂` and `r = 1` the equation is `b = l(π)`, which holds
for every `b = g diag(π, 1) g⁻¹` with `l = g diag(T, 1) g⁻¹`, whereas the slopes of `b σ` need not
be `1` and `0`: they are both `1/2` for some `g`.

## Main definitions and results

* `TauCeti.IsDecentPoint`: decent points, with their period and cocharacter.
* `TauCeti.isDecentPoint_iff_pow_eq`: the semilinear power equation.
* `TauCeti.isDecentPoint_of_twistedNorm_eq_pointsHom`: the criterion for a cocharacter `l` of `G`
  over `E`.
* `TauCeti.isDecentPoint_pointsHom`: for a cocharacter `l` of `G` over `E`, the point `l(π)` is
  decent of period `1`. In particular `π ^ m` is a decent point of the multiplicative group
  (`TauCeti.isDecentPoint_pointsMulEquiv_symm_zpow`).
* `TauCeti.isDecentPoint_trivialCocharacter_iff`: `b` is decent of period `r` with the trivial
  cocharacter exactly when `b σ(b) ⋯ σ^(r-1)(b) = 1`.
* `TauCeti.IsDecentPoint.conj`: twisted conjugation `g b σ(g)⁻¹` by a point `g` fixed by `σ ^ r`
  preserves decency and conjugates the cocharacter by `g`.
* `TauCeti.IsDecentPoint.mapDomain`: the image of a decent point under a homomorphism of groups is
  decent.
* `TauCeti.IsDecentPoint.mapValue`: if `b` is decent for `π` with cocharacter `l`, then `σ b` is
  decent for `σ π` with cocharacter `σ l`.
* `TauCeti.IsDecentPoint.mul_period`: if `σ ^ r` fixes `π`, the period `r` may be replaced by a
  multiple `r n`, with the cocharacter `l ^ n`.
* `TauCeti.IsDecentPoint.cocharacter_unique`: over a domain, for `π` of infinite order, the
  cocharacter is determined by `b` and `r`. Hence `l ^ r' = l' ^ r` for two periods `r` and `r'` of
  `b` such that `σ ^ r` and `σ ^ r'` fix `π`
  (`TauCeti.IsDecentPoint.powCocharacter_eq_powCocharacter`).
* `TauCeti.IsDecentPoint.exists_baseChangeCocharacter_eq`: `l` is defined over the subring of `L`
  fixed by `σ ^ r`, because `σ ^ r` fixes `l` by definition. In the motivating case this subring is
  the unramified extension of `E` of degree `r`.

The remaining results use the rigidity of cocharacters
(`TauCeti.Cocharacter.constPoint_mul_genericPoint_eq_of_mul_mapValue_eq`). They assume that
for `n ≠ 0` the equation `σ ^ r c = π ^ n c` has only the solution `c = 0` in `L`, and the last two
also that `σ π = π`. The first assumption holds if `L` is a field with a valuation `v` preserved by
`σ ^ r` such that `v π ≠ 1` (`Valuation.eq_zero_of_apply_eq_zpow_mul`).

* `TauCeti.IsDecentPoint.mapValue_pow_eq_self_of_mul_mapValue_eq` and
  `TauCeti.IsDecentPoint.conjCocharacter_eq_of_mul_mapValue_eq`: if `b' = g b σ(g)⁻¹` and both are
  decent of period `r`, then `σ ^ r` fixes `g`, and `g` conjugates the cocharacter of `b` to that
  of `b'`. For `b' = b` this says that the twisted centralizer of `b` consists of points fixed by
  `σ ^ r` that centralize the cocharacter (`TauCeti.IsDecentPoint.mapValue_pow_eq_self_of_mul_eq`,
  `TauCeti.IsDecentPoint.mem_levi_of_mul_eq`).
* `TauCeti.IsDecentPoint.conjCocharacter_scalarConjCocharacter`: `b (σ l) b⁻¹ = l`.
* `TauCeti.IsDecentPoint.mapValue_pow_eq_self`: `σ ^ r` fixes `b`. So `b` is defined over the
  subring of `L` fixed by `σ ^ r` (`TauCeti.IsDecentPoint.exists_mapValue_eq`).

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.3.
* M. Rapoport, T. Zink, *Period Spaces for p-divisible Groups*, Annals of Mathematics Studies 141
  (1996), Definition 1.8 and Corollary 1.9.
-/

public section

open TensorProduct WithConv TauCeti.Cocharacter

namespace TauCeti

variable {E L H : Type*}

section Defs

variable [CommSemiring E] [CommSemiring L] [Algebra E L] [Semiring H] [Bialgebra E H]

/-- A point `b` of the affine group `Spec H` with values in `L` is **decent** of period `r`, with
cocharacter `l`, if `r` is positive, `σ ^ r` fixes `l`, and the product `b σ(b) ⋯ σ^(r-1)(b)` of `r`
factors is `l(π)`. When `L` is the completed maximal unramified extension of a nonarchimedean local
field, `σ` is the Frobenius and `π` is a uniformizer, `l` is `r` times the Newton point of `b`. The
definition makes sense for the points of an affine monoid. -/
structure IsDecentPoint (σ : L ≃ₐ[E] L) (π : Lˣ) (b : WithConv (H →ₐ[E] L)) (r : ℕ)
    (l : L ⊗[E] H →ₐc[L] LaurentPolynomial L) : Prop where
  /-- The period is positive. -/
  pos : 0 < r
  /-- The cocharacter is fixed by `σ ^ r`. -/
  scalarConjCocharacter_pow_eq : l.scalarConjCocharacter (σ ^ r) = l
  /-- The product `b σ(b) ⋯ σ^(r-1)(b)`, with `r` factors, is `l(π)`. -/
  twistedNorm_eq : AlgHom.baseChangePointsMulEquiv
    ((AlgHom.mapValue (σ : L →ₐ[E] L)).twistedNorm r b) = pointsHom L l π

variable {σ : L ≃ₐ[E] L} {π : Lˣ} {b : WithConv (H →ₐ[E] L)} {r : ℕ}
variable {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}

/-- Let `l` be a cocharacter defined over `E`. If the product `b σ(b) ⋯ σ^(r-1)(b)` is `l(π)`, then
`b` is decent of period `r`, with cocharacter `l`. -/
theorem isDecentPoint_of_twistedNorm_eq_pointsHom {l : H →ₐc[E] LaurentPolynomial E} (hr : 0 < r)
    (h : (AlgHom.mapValue (σ : L →ₐ[E] L)).twistedNorm r b = pointsHom L l π) :
    IsDecentPoint σ π b r (l.baseChangeCocharacter L) where
  pos := hr
  scalarConjCocharacter_pow_eq := l.scalarConjCocharacter_baseChangeCocharacter _
  twistedNorm_eq := by rw [h, baseChangePointsMulEquiv_pointsHom]

/-- For a cocharacter `l` defined over `E`, the point `l(π)` is decent of period `1`. -/
theorem isDecentPoint_pointsHom (σ : L ≃ₐ[E] L) (π : Lˣ) (l : H →ₐc[E] LaurentPolynomial E) :
    IsDecentPoint σ π (pointsHom L l π) 1 (l.baseChangeCocharacter L) :=
  isDecentPoint_of_twistedNorm_eq_pointsHom one_pos (by simp [-AlgHom.mapValue_apply])

/-- The point `π ^ m` of the multiplicative group is decent of period `1`, with cocharacter
`T ↦ T ^ m`. -/
theorem isDecentPoint_pointsMulEquiv_symm_zpow (σ : L ≃ₐ[E] L) (π : Lˣ) (m : ℤ) :
    IsDecentPoint σ π ((MultiplicativeGroup.pointsMulEquiv (R := E)).symm (π ^ m)) 1
      (((BialgHom.id E (LaurentPolynomial E)).powCocharacter m).baseChangeCocharacter L) := by
  convert isDecentPoint_pointsHom σ π ((BialgHom.id E (LaurentPolynomial E)).powCocharacter m)
  rw [BialgHom.pointsHom_powCocharacter, pointsHom_apply, BialgHom.mapDomain_id,
    MonoidHom.id_apply, MultiplicativeGroup.pointsMulEquiv_symm_apply]

/-- A point is decent of period `r > 0` with the trivial cocharacter exactly when its norm
`b σ(b) ⋯ σ^(r-1)(b)` is `1`. -/
theorem isDecentPoint_trivialCocharacter_iff :
    IsDecentPoint σ π b r (trivialCocharacter L (L ⊗[E] H)) ↔
      0 < r ∧ (AlgHom.mapValue (σ : L →ₐ[E] L)).twistedNorm r b = 1 := by
  refine ⟨fun h ↦ ⟨h.pos, ?_⟩, fun h ↦
    ⟨h.1, BialgHom.scalarConjCocharacter_trivialCocharacter _, ?_⟩⟩
  · simpa [-AlgHom.mapValue_apply] using h.twistedNorm_eq
  · rw [h.2, map_one, pointsHom_trivialCocharacter, one_apply]

/-- The identity of `G(L)` is decent of every positive period, with the trivial cocharacter. -/
theorem isDecentPoint_one (σ : L ≃ₐ[E] L) (π : Lˣ) (hr : 0 < r) :
    IsDecentPoint (H := H) σ π 1 r (trivialCocharacter L (L ⊗[E] H)) :=
  isDecentPoint_trivialCocharacter_iff.2 ⟨hr, MonoidHom.twistedNorm_one _ _⟩

namespace IsDecentPoint

/-- The image of a decent point under a homomorphism of groups over `E` is decent, with the same
period and the image cocharacter. -/
theorem mapDomain {H' : Type*} [Semiring H'] [Bialgebra E H'] (f : H' →ₐc[E] H)
    (h : IsDecentPoint σ π b r l) :
    IsDecentPoint σ π (BialgHom.mapDomain f b) r
      (l.comp (Bialgebra.TensorProduct.map (.id L L) f)) where
  pos := h.pos
  scalarConjCocharacter_pow_eq := by
    rw [BialgHom.scalarConjCocharacter_comp, h.scalarConjCocharacter_pow_eq,
      BialgHom.scalarConj_baseChange]
  twistedNorm_eq := by
    rw [← MonoidHom.map_twistedNorm (BialgHom.mapDomain f)
      (BialgHom.mapDomain_mapValue_apply f (σ : L →ₐ[E] L)),
      BialgHom.baseChangePointsMulEquiv_mapDomain, h.twistedNorm_eq]
    simp [pointsHom_apply, BialgHom.mapDomain_comp]

/-- If `b` is decent for `π` with cocharacter `l`, then `σ b` is decent for `σ π`, with the same
period and the cocharacter `σ l`. The unit `σ π` is called `π'` here, so that `π' = π` can be taken
when `σ` fixes `π`. -/
theorem mapValue (h : IsDecentPoint σ π b r l) {π' : Lˣ} (hπ' : σ π = π') :
    IsDecentPoint σ π' (AlgHom.mapValue (σ : L →ₐ[E] L) b) r (l.scalarConjCocharacter σ) where
  pos := h.pos
  scalarConjCocharacter_pow_eq := by
    rw [← BialgHom.scalarConjCocharacter_mul, ← pow_succ, pow_succ',
      BialgHom.scalarConjCocharacter_mul, h.scalarConjCocharacter_pow_eq]
  twistedNorm_eq := by
    have hu : Units.map (σ : L →ₐ[E] L).toMonoidHom π = π' := Units.ext (by simpa using hπ')
    have hn := MonoidHom.iterate_twistedNorm (AlgHom.mapValue (σ : L →ₐ[E] L)) 1 r b
    rw [Function.iterate_one] at hn
    rw [← hn, ← MulEquiv.eq_symm_apply, (MulEquiv.eq_symm_apply _).2 h.twistedNorm_eq,
      BialgHom.mapValue_baseChangePointsMulEquiv_symm_pointsHom σ l (fun _ ↦ by simp), hu]

/-- A decent point of period `r` with cocharacter `l` is decent of period `r n` with cocharacter
`l ^ n`, for every positive `n`, if `σ ^ r` fixes `π`. -/
theorem mul_period (h : IsDecentPoint σ π b r l) (hπ : (σ ^ r) π = π) {n : ℕ} (hn : 0 < n) :
    IsDecentPoint σ π b (r * n) (l.powCocharacter n) where
  pos := Nat.mul_pos h.pos hn
  scalarConjCocharacter_pow_eq := by
    rw [BialgHom.scalarConjCocharacter_powCocharacter, pow_mul,
      BialgHom.scalarConjCocharacter_pow_eq_self h.scalarConjCocharacter_pow_eq]
  twistedNorm_eq := by
    have hu : Units.map ((σ ^ r : L ≃ₐ[E] L) : L →ₐ[E] L).toMonoidHom π = π :=
      Units.ext (by simpa using hπ)
    -- The norm of length `r` is `l(π)`, which `σ ^ r` fixes.
    have hfix : (AlgHom.mapValue (σ : L →ₐ[E] L))^[r]
        ((AlgHom.mapValue (σ : L →ₐ[E] L)).twistedNorm r b) =
          (AlgHom.mapValue (σ : L →ₐ[E] L)).twistedNorm r b := by
      rw [AlgEquiv.iterate_mapValue, (MulEquiv.eq_symm_apply _).2 h.twistedNorm_eq,
        BialgHom.mapValue_baseChangePointsMulEquiv_symm_pointsHom (σ ^ r) l (fun _ ↦ by simp), hu,
        h.scalarConjCocharacter_pow_eq]
    rw [MonoidHom.twistedNorm_mul_eq_pow_of_iterate_twistedNorm_eq _ hfix, map_pow,
      h.twistedNorm_eq, BialgHom.pointsHom_powCocharacter, zpow_natCast, map_pow]

/-- **Descent of the cocharacter of a decent point.** The cocharacter of a decent point of period
`r` comes from a cocharacter over the subring `K` of `L` fixed by `σ ^ r`. -/
theorem exists_baseChangeCocharacter_eq {K : Type*} [CommSemiring K] [Algebra E K] [Algebra K L]
    [IsScalarTower E K L] (h : IsDecentPoint σ π b r l) (hK : Function.Injective (algebraMap K L))
    (hr : {x | (σ ^ r) x = x} = Set.range (algebraMap K L)) :
    ∃ l₀ : K ⊗[E] H →ₐc[K] LaurentPolynomial K, (l₀.baseChangeCocharacter L).comp
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv E K H L).symm.toBialgHom = l :=
  (BialgHom.scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter K hK hr l).1
    h.scalarConjCocharacter_pow_eq

end IsDecentPoint

end Defs

section Domain

variable [CommSemiring E] [CommRing L] [IsDomain L] [Algebra E L] [Semiring H] [Bialgebra E H]
variable {σ : L ≃ₐ[E] L} {π : Lˣ} {b : WithConv (H →ₐ[E] L)} {r r' : ℕ}
variable {l l' : L ⊗[E] H →ₐc[L] LaurentPolynomial L}

/-- The cocharacter of a decent point is determined by the point and the period, if `π` has infinite
order. -/
theorem IsDecentPoint.cocharacter_unique (h : IsDecentPoint σ π b r l)
    (h' : IsDecentPoint σ π b r l') (hπ : ¬IsOfFinOrder π) : l = l' :=
  BialgHom.eq_of_pointsHom_eq Function.injective_id hπ
    (h.twistedNorm_eq.symm.trans h'.twistedNorm_eq)

/-- Let `r` and `r'` be two periods of a decent point such that `σ ^ r` and `σ ^ r'` fix `π`, and
let `π` have infinite order. Then the cocharacters `l` and `l'` for these periods satisfy
`l ^ r' = l' ^ r`: the rational cocharacter `l / r` is the same for both periods. -/
theorem IsDecentPoint.powCocharacter_eq_powCocharacter (h : IsDecentPoint σ π b r l)
    (h' : IsDecentPoint σ π b r' l') (hr : (σ ^ r) π = π) (hr' : (σ ^ r') π = π)
    (hπ : ¬IsOfFinOrder π) : l.powCocharacter r' = l'.powCocharacter r :=
  (h.mul_period hr h'.pos).cocharacter_unique (mul_comm r' r ▸ h'.mul_period hr' h.pos) hπ

end Domain

section Group

variable [CommSemiring E] [CommSemiring L] [Algebra E L] [Semiring H] [HopfAlgebra E H]
variable {σ : L ≃ₐ[E] L} {π : Lˣ} {b : WithConv (H →ₐ[E] L)} {r : ℕ}
variable {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}

/-- **The semilinear power equation.** The equation that defines a decent point is
`(b σ) ^ r = l(π) σ ^ r` in the semidirect product of `G(L)` with the infinite cyclic group whose
generator `σ` acts on `G(L)` through the automorphism `σ` of `L`. -/
theorem isDecentPoint_iff_pow_eq :
    IsDecentPoint σ π b r l ↔ 0 < r ∧ l.scalarConjCocharacter (σ ^ r) = l ∧
      (SemidirectProduct.inl b * SemidirectProduct.inr (Multiplicative.ofAdd 1) :
          WithConv (H →ₐ[E] L) ⋊[zpowersHom _ (σ.mapValueMulEquiv (H := H) : MulAut _)]
            Multiplicative ℤ) ^ r =
        SemidirectProduct.inl (AlgHom.baseChangePointsMulEquiv.symm (pointsHom L l π)) *
          SemidirectProduct.inr (Multiplicative.ofAdd 1 ^ r) := by
  have hφ : (zpowersHom _ (σ.mapValueMulEquiv (H := H) : MulAut (WithConv (H →ₐ[E] L)))
      (Multiplicative.ofAdd 1)).toMonoidHom = AlgHom.mapValue (σ : L →ₐ[E] L) := by
    ext g : 1
    simp
  rw [inl_mul_inr_pow, hφ, mul_left_inj, SemidirectProduct.inl_injective.eq_iff,
    MulEquiv.eq_symm_apply]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

end Group

section Conj

variable [CommSemiring E] [CommSemiring L] [Algebra E L] [CommSemiring H] [HopfAlgebra E H]
variable {σ : L ≃ₐ[E] L} {π : Lˣ} {b : WithConv (H →ₐ[E] L)} {r : ℕ}
variable {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}

/-- If `b` is decent of period `r` with cocharacter `l` and `σ ^ r` fixes the point `g`, then the
twisted conjugate `g b σ(g)⁻¹` is decent of period `r` with cocharacter `g l g⁻¹`. -/
theorem IsDecentPoint.conj (h : IsDecentPoint σ π b r l) {g : WithConv (H →ₐ[E] L)}
    (hg : AlgHom.mapValue ((σ ^ r : L ≃ₐ[E] L) : L →ₐ[E] L) g = g) :
    IsDecentPoint σ π (g * b * (AlgHom.mapValue (σ : L →ₐ[E] L) g)⁻¹) r
      (l.conjCocharacter (AlgHom.baseChangePointsMulEquiv g)) where
  pos := h.pos
  scalarConjCocharacter_pow_eq := by
    rw [BialgHom.scalarConjCocharacter_conjCocharacter, h.scalarConjCocharacter_pow_eq, hg]
  twistedNorm_eq := by
    rw [MonoidHom.twistedNorm_mul_mul_inv_apply, AlgEquiv.iterate_mapValue, hg, map_mul,
      map_mul, h.twistedNorm_eq, map_inv, BialgHom.pointsHom_conjCocharacter]
    simp

end Conj

namespace IsDecentPoint

variable [CommSemiring E] [CommSemiring L] [Algebra E L]
variable {σ : L ≃ₐ[E] L} {π : Lˣ} {r : ℕ}

section Points

variable [Semiring H] [Bialgebra E H] {b b' g : WithConv (H →ₐ[E] L)}
variable {l l' : L ⊗[E] H →ₐc[L] LaurentPolynomial L}

/-- If `b' σ(g) = g b`, then `l'(π) σ^r(g) = g l(π)`. This is the hypothesis of the rigidity
theorems for cocharacters. -/
private theorem pointsHom_mul_mapValue_pow (h : IsDecentPoint σ π b r l)
    (h' : IsDecentPoint σ π b' r l') (hb : b' * AlgHom.mapValue (σ : L →ₐ[E] L) g = g * b) :
    pointsHom L l' π * AlgHom.baseChangePointsMulEquiv
        (AlgHom.mapValue ((σ ^ r : L ≃ₐ[E] L) : L →ₐ[E] L) g) =
      AlgHom.baseChangePointsMulEquiv g * pointsHom L l π := by
  rw [← h.twistedNorm_eq, ← h'.twistedNorm_eq, ← map_mul, ← map_mul,
    ← MonoidHom.twistedNorm_mul_iterate_of_mul_apply_eq _ hb, AlgEquiv.iterate_mapValue]

/-- Suppose that `σ ^ r c = π ^ n c` implies `c = 0` for `n ≠ 0`. If `b' σ(g) = g b` for two decent
points `b` and `b'` of the same period `r`, then `σ ^ r` fixes `g`. -/
theorem mapValue_pow_eq_self_of_mul_mapValue_eq (h : IsDecentPoint σ π b r l)
    (h' : IsDecentPoint σ π b' r l')
    (hπ : ∀ n : ℤ, n ≠ 0 → ∀ c, (σ ^ r) c = ((π ^ n : Lˣ) : L) * c → c = 0)
    (hb : b' * AlgHom.mapValue (σ : L →ₐ[E] L) g = g * b) :
    AlgHom.mapValue ((σ ^ r : L ≃ₐ[E] L) : L →ₐ[E] L) g = g :=
  Cocharacter.mapValue_eq_self_of_mul_mapValue_eq hπ
    h.scalarConjCocharacter_pow_eq h'.scalarConjCocharacter_pow_eq
    (h.pointsHom_mul_mapValue_pow h' hb)

/-- Suppose that `σ` fixes `π` and that `σ ^ r c = π ^ n c` implies `c = 0` for `n ≠ 0`. Then
`σ ^ r` fixes every decent point of period `r`. -/
theorem mapValue_pow_eq_self (h : IsDecentPoint σ π b r l) (hσ : σ π = π)
    (hπ : ∀ n : ℤ, n ≠ 0 → ∀ c, (σ ^ r) c = ((π ^ n : Lˣ) : L) * c → c = 0) :
    AlgHom.mapValue ((σ ^ r : L ≃ₐ[E] L) : L →ₐ[E] L) b = b :=
  (h.mapValue hσ).mapValue_pow_eq_self_of_mul_mapValue_eq h hπ rfl

/-- Suppose that `σ ^ r c = π ^ n c` implies `c = 0` for `n ≠ 0`. Then the twisted centralizer of a
decent point `b` of period `r` consists of points fixed by `σ ^ r`: if
`g b = b σ(g)`, then `σ ^ r` fixes `g`. -/
theorem mapValue_pow_eq_self_of_mul_eq (h : IsDecentPoint σ π b r l)
    (hπ : ∀ n : ℤ, n ≠ 0 → ∀ c, (σ ^ r) c = ((π ^ n : Lˣ) : L) * c → c = 0)
    (hg : g * b = b * AlgHom.mapValue (σ : L →ₐ[E] L) g) :
    AlgHom.mapValue ((σ ^ r : L ≃ₐ[E] L) : L →ₐ[E] L) g = g :=
  h.mapValue_pow_eq_self_of_mul_mapValue_eq h hπ hg.symm

/-- **Descent of a decent point.** Suppose that `σ` fixes `π` and that `σ ^ r c = π ^ n c` implies
`c = 0` for `n ≠ 0`. Then a decent point of period `r` comes from a point over the subring `K` of
`L` fixed by `σ ^ r`. -/
theorem exists_mapValue_eq {K : Type*} [CommSemiring K] [Algebra E K] [Algebra K L]
    [IsScalarTower E K L] (h : IsDecentPoint σ π b r l) (hσ : σ π = π)
    (hπ : ∀ n : ℤ, n ≠ 0 → ∀ c, (σ ^ r) c = ((π ^ n : Lˣ) : L) * c → c = 0)
    (hK : Function.Injective (algebraMap K L))
    (hr : {x | (σ ^ r) x = x} = Set.range (algebraMap K L)) :
    ∃ b₀ : WithConv (H →ₐ[E] K), AlgHom.mapValue (IsScalarTower.toAlgHom E K L) b₀ = b :=
  (AlgHom.mem_mrange_mapValue_iff_mapValue_eq hK hr).2 (h.mapValue_pow_eq_self hσ hπ)

end Points

section Levi

variable [Semiring H] [HopfAlgebra E H] {b g : WithConv (H →ₐ[E] L)}
variable {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}

/-- Suppose that `σ ^ r c = π ^ n c` implies `c = 0` for `n ≠ 0`. Then the twisted centralizer of a
decent point of period `r` centralizes its cocharacter `l`: if `g b = b σ(g)`, then
`g` lies in the centralizer `levi L l` of `l`. -/
theorem mem_levi_of_mul_eq (h : IsDecentPoint σ π b r l)
    (hπ : ∀ n : ℤ, n ≠ 0 → ∀ c, (σ ^ r) c = ((π ^ n : Lˣ) : L) * c → c = 0)
    (hg : g * b = b * AlgHom.mapValue (σ : L →ₐ[E] L) g) :
    AlgHom.baseChangePointsMulEquiv g ∈ levi L l :=
  mem_levi_iff.2 <| by
    rw [conjugate_apply, mul_inv_eq_iff_eq_mul]
    exact (constPoint_mul_genericPoint_eq_of_mul_mapValue_eq hπ
      h.scalarConjCocharacter_pow_eq h.scalarConjCocharacter_pow_eq
      (h.pointsHom_mul_mapValue_pow h hg.symm)).symm

end Levi

section Cocharacters

variable [CommSemiring H] [HopfAlgebra E H] {b b' g : WithConv (H →ₐ[E] L)}
variable {l l' : L ⊗[E] H →ₐc[L] LaurentPolynomial L}

/-- Suppose that `σ ^ r c = π ^ n c` implies `c = 0` for `n ≠ 0`. If `b' σ(g) = g b` for two decent
points `b` and `b'` of the same period `r`, then `g` conjugates the cocharacter of `b` to the
cocharacter of `b'`. -/
theorem conjCocharacter_eq_of_mul_mapValue_eq (h : IsDecentPoint σ π b r l)
    (h' : IsDecentPoint σ π b' r l')
    (hπ : ∀ n : ℤ, n ≠ 0 → ∀ c, (σ ^ r) c = ((π ^ n : Lˣ) : L) * c → c = 0)
    (hb : b' * AlgHom.mapValue (σ : L →ₐ[E] L) g = g * b) :
    l.conjCocharacter (AlgHom.baseChangePointsMulEquiv g) = l' :=
  BialgHom.conjCocharacter_eq_of_mul_mapValue_eq hπ
    h.scalarConjCocharacter_pow_eq h'.scalarConjCocharacter_pow_eq
    (h.pointsHom_mul_mapValue_pow h' hb)

/-- Suppose that `σ` fixes `π` and that `σ ^ r c = π ^ n c` implies `c = 0` for `n ≠ 0`. Then a
decent point `b` of period `r` conjugates `σ l` to its cocharacter `l`. -/
theorem conjCocharacter_scalarConjCocharacter (h : IsDecentPoint σ π b r l) (hσ : σ π = π)
    (hπ : ∀ n : ℤ, n ≠ 0 → ∀ c, (σ ^ r) c = ((π ^ n : Lˣ) : L) * c → c = 0) :
    (l.scalarConjCocharacter σ).conjCocharacter (AlgHom.baseChangePointsMulEquiv b) = l :=
  (h.mapValue hσ).conjCocharacter_eq_of_mul_mapValue_eq h hπ rfl

end Cocharacters

end IsDecentPoint

end TauCeti
