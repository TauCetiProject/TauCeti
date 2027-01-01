/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Prod

/-!
# Trace pairings on projection `K₀`-groups

Let `R` be a star ring. For any map `f : R → M` into an additive commutative monoid whose
diagonal sums `f_m(p) = ∑ i, f (p i i)` agree on Murray–von Neumann equivalent matrix projections
of any sizes, the diagonal sum is additive under block sum, so it is an additive map
`V(R) →+ M` on the projection monoid (`TauCeti.ProjectionMonoid.diagSumHom`).

An additive map `f : R →+ M` into an abelian group with `f (a * b) = f (b * a)`, a *tracial* map,
has this invariance (`Matrix.IsMurrayVonNeumannEquivalent.sum_map_eq`), so it induces the
**trace pairing**
`f_* : K₀(R) →+ M` on the projection `K₀`-group (`TauCeti.ProjectionKZero.tracePairing`),
restricting to the diagonal sum on `V(R)` (`TauCeti.ProjectionKZero.tracePairing_of`) and natural
under star ring homomorphisms (`TauCeti.ProjectionKZero.tracePairing_comp_map`). Neither
positivity nor linearity enters.

On a product, the pairing is computed summand by summand
(`TauCeti.ProjectionKZero.tracePairing_prod`): this is the decomposition
`x = inl_* (fst_* x) + inr_* (snd_* x)` of `K₀(R × S) ≃+ K₀(R) × K₀(S)` together with naturality.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  §6.9.
-/

public section

noncomputable section

open Matrix Algebra

namespace TauCeti

namespace ProjectionMonoid

section diagSumHom

variable {R M : Type*} [NonUnitalSemiring R] [StarRing R] [AddCommMonoid M] {m : Type*}
  [Fintype m] (f : R → M)
  (hf : ∀ {k l : ℕ} {p : Matrix (Fin k) (Fin k) R} {q : Matrix (Fin l) (Fin l) R},
    IsMurrayVonNeumannEquivalent p q → ∑ i, f (p i i) = ∑ i, f (q i i))

/-- The diagonal sum, as a function on `V(R)`, at the class of a projection indexed by any finite
type. -/
private theorem lift_sum_mk {p : Matrix m m R} (hp : IsStarProjection p) :
    lift (fun p _ ↦ ∑ i, f (p i i)) (fun _ _ h ↦ hf h) (mk p hp) = ∑ i, f (p i i) := by
  rw [lift_mk_of_equiv _ _ hp (Fintype.equivFin m)]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Fintype.equivFin m).symm.sum_comp fun i ↦ f (p i i)

/-- The **diagonal sum** `[p] ↦ ∑ i, f (p i i)` on `V(R)`, as an additive monoid homomorphism,
for a map `f` whose diagonal sums agree on Murray–von Neumann equivalent projections. -/
def diagSumHom : ProjectionMonoid R →+ M where
  toFun := lift (fun p _ ↦ ∑ i, f (p i i)) fun _ _ h ↦ hf h
  map_zero' := by
    rw [← mk_zero (m := Fin 0), lift_sum_mk]
    simp
  map_add' x y := by
    induction x using ind with | mk k p hp => ?_
    induction y using ind with | mk l q hq => ?_
    rw [← mk_fromBlocks, lift_sum_mk, lift_sum_mk, lift_sum_mk]
    simp [Fintype.sum_sum_type]

/-- The diagonal sum sends the class of a matrix projection `p` to `∑ i, f (p i i)`. -/
@[simp]
theorem diagSumHom_mk {p : Matrix m m R} (hp : IsStarProjection p) :
    diagSumHom f @hf (mk p hp) = ∑ i, f (p i i) :=
  lift_sum_mk f @hf hp

/- The statement above writes `@hf` so that this argument is not eta-expanded through its implicit
binders, as for `TauCeti.ProjectionMonoid.lift_mk`. -/

end diagSumHom

end ProjectionMonoid

namespace ProjectionKZero

variable {R S M : Type*} [NonUnitalSemiring R] [StarRing R] [NonUnitalSemiring S] [StarRing S]
  [AddCommGroup M] {m : Type*} [Fintype m]

/-- The **trace pairing** `f_* : K₀(R) →+ M` of a tracial additive map `f : R →+ M`, induced by
the unnormalized matrix trace `f_m(p) = ∑ i, f (p i i)`. -/
def tracePairing (f : R →+ M) (hf : ∀ a b, f (a * b) = f (b * a)) : ProjectionKZero R →+ M :=
  GrothendieckAddGroup.lift (ProjectionMonoid.diagSumHom f fun h ↦ h.sum_map_eq f hf)

/-- On the image of `V(R)`, the trace pairing restricts to the diagonal sum
`TauCeti.ProjectionMonoid.diagSumHom`. -/
theorem tracePairing_of (f : R →+ M) (hf : ∀ a b, f (a * b) = f (b * a))
    (x : ProjectionMonoid R) :
    tracePairing f hf (GrothendieckAddGroup.of x) =
      ProjectionMonoid.diagSumHom f (fun h ↦ h.sum_map_eq f hf) x :=
  GrothendieckAddGroup.lift_of _ _

/-- The trace pairing sends the class of `p` to `∑ i, f (p i i)`. -/
theorem tracePairing_of_mk (f : R →+ M) (hf : ∀ a b, f (a * b) = f (b * a)) {p : Matrix m m R}
    (hp : IsStarProjection p) :
    tracePairing f hf (GrothendieckAddGroup.of (ProjectionMonoid.mk p hp)) = ∑ i, f (p i i) :=
  (tracePairing_of f hf _).trans (ProjectionMonoid.diagSumHom_mk _ _ hp)

/-- **Naturality.** For a star ring homomorphism `φ : R → S` and a tracial `f : S →+ M`, the
pairing of `f ∘ φ` is the pairing of `f` composed with `φ_* : K₀(R) → K₀(S)`. -/
theorem tracePairing_comp_map (φ : R →⋆ₙ+* S) (f : S →+ M) (hf : ∀ a b, f (a * b) = f (b * a)) :
    tracePairing (f.comp φ.toNonUnitalRingHom.toAddMonoidHom)
        (fun a b ↦ by simpa using hf (φ a) (φ b)) =
      (tracePairing f hf).comp (map φ) := by
  refine GrothendieckAddGroup.addHom_ext fun x ↦ ?_
  induction x using ProjectionMonoid.ind with
  | mk k p hp =>
    rw [AddMonoidHom.comp_apply, map_of_mk, tracePairing_of_mk, tracePairing_of_mk]
    simp

/-- The trace pairing depends only on the map `f`. -/
theorem tracePairing_congr {f f' : R →+ M} (h : f = f') (hf : ∀ a b, f (a * b) = f (b * a))
    (hf' : ∀ a b, f' (a * b) = f' (b * a)) : tracePairing f hf = tracePairing f' hf' := by
  subst h
  rfl

/-- **The trace pairing of a product is computed summand by summand**: for a tracial
`f : R × S →+ M`, `f_* x = (f ∘ inl)_* (fst_* x) + (f ∘ inr)_* (snd_* x)`. -/
theorem tracePairing_prod (f : R × S →+ M) (hf : ∀ a b, f (a * b) = f (b * a))
    (x : ProjectionKZero (R × S)) :
    tracePairing f hf x =
      tracePairing (f.comp (NonUnitalStarRingHom.inl R S).toNonUnitalRingHom.toAddMonoidHom)
          (fun a b ↦ by simpa using hf (a, 0) (b, 0))
          (map (NonUnitalStarRingHom.fst R S) x) +
        tracePairing (f.comp (NonUnitalStarRingHom.inr R S).toNonUnitalRingHom.toAddMonoidHom)
          (fun a b ↦ by simpa using hf (0, a) (0, b))
          (map (NonUnitalStarRingHom.snd R S) x) := by
  conv_lhs => rw [← map_inl_map_fst_add_map_inr_map_snd x]
  rw [map_add, tracePairing_comp_map, tracePairing_comp_map, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply]

end ProjectionKZero

end TauCeti
