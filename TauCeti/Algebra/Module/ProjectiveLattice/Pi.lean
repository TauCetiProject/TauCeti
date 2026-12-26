/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Determinant
import TauCeti.Algebra.Module.Projective.Pi
import TauCeti.RingTheory.Ideal.Maps

/-!
# Lattices over a finite product of rings

Let `n` be a natural number and `f k : A →+* B k` finitely many ring maps which identify `A` with
the product `∏ B k`, such that `n` is a nonzerodivisor on each `B k`, that is, `B k` embeds in
`(B k)[1/n]`. Then a finite projective `A`-lattice in `A[1/n]^ι` is the same as a family of
finite projective `B k`-lattices in the `(B k)[1/n]^ι`, by base change along the `f k`.

## Main results

* `TauCeti.ProjectiveLattice.mem_iff_forall_compLeft_mem_awayNatCastBaseChange`: a vector lies in a
  lattice exactly when all its components lie in the base changes.
* `TauCeti.ProjectiveLattice.existsUnique_forall_awayNatCastBaseChange_eq`: every family of lattices
  over the factors comes from a unique lattice over `A`.
* `TauCeti.ProjectiveLattice.hasDeterminant_iff_forall_awayNatCastBaseChange`: a lattice has
  determinant `d` exactly when its base changes have determinant the components of `d`.
-/

public section

namespace TauCeti.ProjectiveLattice

variable {n : ℕ} {ι κ : Type*} {A : Type*} [CommRing A] {B : κ → Type*}
  [∀ k, CommRing (B k)] {f : ∀ k, A →+* B k}

variable [Finite ι] [Finite κ] [∀ k, FaithfulSMul (B k) (Localization.Away (n : B k))]

/-- If `f k : A →+* B k` identify `A` with a finite product and `n` is a nonzerodivisor on each
`B k`, a vector lies in a lattice `Λ` over `A` exactly when each of its components lies in the base
change of `Λ` to `B k`. -/
theorem mem_iff_forall_compLeft_mem_awayNatCastBaseChange (hf : Function.Bijective (RingHom.pi f))
    {Λ : ProjectiveLattice A (Localization.Away (n : A)) (ι → Localization.Away (n : A))}
    {v : ι → Localization.Away (n : A)} :
    v ∈ Λ ↔ ∀ k, (Localization.awayNatCastMap n (f k)).compLeft ι v ∈
      Λ.awayNatCastBaseChange (f k) := by
  classical
  refine ⟨fun hv k ↦ compLeft_mem_awayNatCastBaseChange (f k) hv, fun h ↦ ?_⟩
  have := Fintype.ofFinite κ
  let c (k : κ) := (Localization.awayNatCastSemilinearMap n (f k)).compLeftSemilinear ι
  have hc (k : κ) (v) : c k v = (Localization.awayNatCastMap n (f k)).compLeft ι v :=
    congrFun (Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap n (f k) ι) v
  -- Since `f k` is surjective, the image of `Λ` over `B k` is already a submodule.
  have himage (k : κ) : ∃ w ∈ Λ, c k w = c k v := by
    simp only [hc]
    exact (mem_awayNatCastBaseChange_iff_of_surjective (f k) fun b ↦
      (hf.surjective (Pi.single k b)).imp fun a ha ↦ by simpa using congrFun ha k).mp (h k)
  choose w hw hwv using himage
  choose s hs using fun k ↦ hf.surjective (Pi.single k 1)
  have hs' (k l : κ) : f l (s k) = Pi.single (M := B) k 1 l := congrFun (hs k) l
  have hsum : v = ∑ k, s k • w k := by
    refine (Localization.bijective_compLeft_awayNatCastMap n ι hf).injective <| funext fun l ↦ ?_
    simp only [← hc]
    rw [map_sum, Finset.sum_eq_single l]
    · rw [map_smulₛₗ, hs', Pi.single_eq_same, one_smul, hwv]
    · intro k _ hk
      rw [map_smulₛₗ, hs', Pi.single_eq_of_ne hk.symm, zero_smul]
    · simp
  rw [hsum]
  exact sum_mem fun k _ ↦ SMulMemClass.smul_mem _ (hw k)

omit [Finite ι] [∀ k, FaithfulSMul (B k) (Localization.Away (n : B k))] in
/-- The lattice over `A` with given components over the factors `Bₖ`. -/
private theorem exists_forall_mem_iff (hf : Function.Bijective (RingHom.pi f))
    (Λ : ∀ k, ProjectiveLattice (B k) (Localization.Away (n : B k))
      (ι → Localization.Away (n : B k))) :
    ∃ Λ₀ : ProjectiveLattice A (Localization.Away (n : A)) (ι → Localization.Away (n : A)),
      ∀ v, v ∈ Λ₀ ↔ ∀ k, (Localization.awayNatCastMap n (f k)).compLeft ι v ∈ Λ k := by
  classical
  have := Fintype.ofFinite κ
  have hb := Localization.bijective_compLeft_awayNatCastMap n ι hf
  let := fun k ↦ (f k).toAlgebra
  let c (k : κ) : (ι → Localization.Away (n : A)) →ₗ[A] ι → Localization.Away (n : B k) :=
    { toFun := (Localization.awayNatCastMap n (f k)).compLeft ι
      map_add' := map_add _
      map_smul' := fun a v ↦ by
        have := map_smulₛₗ
          ((Localization.awayNatCastSemilinearMap n (f k)).compLeftSemilinear ι) a v
        rw [Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap] at this
        exact this.trans (algebraMap_smul (B k) a _) }
  let P : Submodule A (ι → Localization.Away (n : A)) :=
    ⨅ k, ((Λ k).toSubmodule.restrictScalars A).comap (c k)
  have hP (v : ι → Localization.Away (n : A)) : v ∈ P ↔ ∀ k, c k v ∈ Λ k := by
    simp [P, Submodule.mem_iInf]
  -- As an `A`-module, `P` is the product of the lattices `Λ k`.
  let e : P ≃ₗ[A] ∀ k, (Λ k).toSubmodule := .ofBijective
    (LinearMap.pi fun k ↦ ((c k).restrict (q := (Λ k).toSubmodule.restrictScalars A)
      fun v hv ↦ (hP v).mp hv k)) <| by
    refine ⟨fun v w h ↦ Subtype.ext (hb.injective (funext fun k ↦
      congrArg Subtype.val (congrFun h k))), fun w ↦ ?_⟩
    obtain ⟨v, hv⟩ := hb.surjective fun k ↦ (w k : ι → Localization.Away (n : B k))
    have hv' (k : κ) : c k v = w k := congrFun hv k
    exact ⟨⟨v, (hP v).mpr fun k ↦ hv' k ▸ (w k).property⟩, funext fun k ↦ Subtype.ext (hv' k)⟩
  obtain ⟨_, _⟩ := Module.finite_and_projective_pi_of_bijective hf fun k ↦ (Λ k).toSubmodule
  refine ⟨⟨P, Module.Finite.iff_fg.mp (.equiv e.symm), .of_equiv e.symm,
    (Submodule.span_eq_top_iff_forall_exists_smul_mem (Submonoid.powers (n : A))).mpr
      fun v ↦ ?_⟩, hP⟩
  choose s hs h using fun k ↦ (Submodule.span_eq_top_iff_forall_exists_smul_mem
    (Submonoid.powers (n : B k))).mp (Λ k).span_eq_top (c k v)
  choose m hm using hs
  refine ⟨_, ⟨∑ k, m k, rfl⟩, (hP _).mpr fun k ↦ ?_⟩
  have : c k ((n : A) ^ (∑ k, m k) • v) =
      (n : B k) ^ (∑ l ∈ Finset.univ.erase k, m l) • s k • c k v := by
    rw [← hm, smul_smul, ← pow_add, Finset.sum_erase_add _ _ (Finset.mem_univ k), map_smul,
      ← algebraMap_smul (B k), map_pow, map_natCast]
  exact this ▸ SMulMemClass.smul_mem _ (h k)

/-- **Lattices over a finite product.** If `f k : A →+* B k` identify `A` with a finite product and
`n` is a nonzerodivisor on each `B k`, every family of lattices over the `B k` is the family of base
changes of a unique lattice over `A`. -/
theorem existsUnique_forall_awayNatCastBaseChange_eq (hf : Function.Bijective (RingHom.pi f))
    (Λ : ∀ k, ProjectiveLattice (B k) (Localization.Away (n : B k))
      (ι → Localization.Away (n : B k))) :
    ∃! Λ₀ : ProjectiveLattice A (Localization.Away (n : A)) (ι → Localization.Away (n : A)),
      ∀ k, Λ₀.awayNatCastBaseChange (f k) = Λ k := by
  classical
  obtain ⟨Λ₀, h₀⟩ := exists_forall_mem_iff hf Λ
  refine ⟨Λ₀, fun k ↦ ?_, fun Λ' h ↦ ext fun v ↦ ?_⟩
  · rw [← toSubmodule_inj]
    refine le_antisymm ((toSubmodule_awayNatCastBaseChange_le_iff _).mpr fun v hv ↦
      (h₀ v).mp hv k) fun x hx ↦ ?_
    -- Extend `x` by zero to the other factors.
    obtain ⟨v, hv⟩ := (Localization.bijective_compLeft_awayNatCastMap n ι hf).surjective
      (Pi.single k x)
    have hv' (l : κ) : (Localization.awayNatCastMap n (f l)).compLeft ι v =
      Pi.single (M := fun k ↦ ι → Localization.Away (n : B k)) k x l := congrFun hv l
    have hv₀ : v ∈ Λ₀ := (h₀ v).mpr fun l ↦ by
      rw [hv']
      obtain rfl | hl := eq_or_ne l k
      · rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hl]
        exact zero_mem _
    have hvk := compLeft_mem_awayNatCastBaseChange (f k) hv₀
    rwa [hv', Pi.single_eq_same] at hvk
  · rw [mem_iff_forall_compLeft_mem_awayNatCastBaseChange hf, h₀]
    simp only [h]

/-- If `f k : A →+* B k` identify `A` with a finite product and `n` is a nonzerodivisor on each
`B k`, a lattice over `A` has determinant `d` exactly when its base change to each `B k` has
determinant `f k d`. -/
theorem hasDeterminant_iff_forall_awayNatCastBaseChange {ι : Type*} [Fintype ι]
    [FaithfulSMul A (Localization.Away (n : A))] (hf : Function.Bijective (RingHom.pi f)) {d : A}
    {Λ : ProjectiveLattice A (Localization.Away (n : A)) (ι → Localization.Away (n : A))} :
    Λ.HasDeterminant d ↔ ∀ k, (Λ.awayNatCastBaseChange (f k)).HasDeterminant (f k d) := by
  refine ⟨fun h k ↦ h.awayNatCastBaseChange (f k), fun h ↦ ?_⟩
  have hle : Λ ≤ standard _ _ ι := fun v hv ↦
    (mem_iff_forall_compLeft_mem_awayNatCastBaseChange hf).mpr fun k ↦ by
      rw [awayNatCastBaseChange_standard]
      exact (h k).le_standard (compLeft_mem_awayNatCastBaseChange (f k) hv)
  refine hasDeterminant_iff.mpr ⟨hle, ?_⟩
  -- An ideal of a finite product is determined by its extensions to the factors.
  let e := RingEquiv.ofBijective _ hf
  have hinj : Function.Injective (Ideal.map (e : A →+* ∀ k, B k)) :=
    e.idealComapOrderIso.symm.injective
  have he (k : κ) : (Pi.evalRingHom B k).comp (e : A →+* ∀ k, B k) = f k := RingHom.ext fun _ ↦ rfl
  refine hinj <| (Ideal.map_eq_pi_of_map_evalRingHom _ _ (fun k ↦ Ideal.span {f k d})
    fun k ↦ ?_).trans (Ideal.map_eq_pi_of_map_evalRingHom _ _ _ fun k ↦ ?_).symm
  · rw [he, ← minorsIdeal_integral_awayNatCastBaseChange (f k) hle, (hasDeterminant_iff.mp (h k)).2]
  · rw [he, Ideal.map_span, Set.image_singleton]

end TauCeti.ProjectiveLattice
