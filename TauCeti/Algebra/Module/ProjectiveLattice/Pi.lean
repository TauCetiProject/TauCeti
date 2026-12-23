/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.AwayNatCast

/-!
# Lattices over a finite product of rings

Let `n` be a natural number and `f k : A →+* B k` finitely many ring maps which identify `A` with
the product `∏ B k`. Then a finite projective `A`-lattice in `A[1/n]^ι` is the same as a family of
finite projective `B k`-lattices in the `(B k)[1/n]^ι`, by base change along the `f k`.

## Main results

* `TauCeti.ProjectiveLattice.mem_iff_forall_compLeft_mem_awayNatCastBaseChange`: a vector lies in a
  lattice exactly when all its components lie in the base changes.
* `TauCeti.ProjectiveLattice.existsUnique_forall_awayNatCastBaseChange_eq`: every family of lattices
  over the factors comes from a unique lattice over `A`.
-/

public section

namespace TauCeti.ProjectiveLattice

variable {n : ℕ} {ι κ : Type*} {A : Type*} [CommRing A] {B : κ → Type*}
  [∀ k, CommRing (B k)] {f : ∀ k, A →+* B k}

section Comparison

variable [Finite ι] [Finite κ] [∀ k, FaithfulSMul (B k) (Localization.Away (n : B k))]

/-- Vectors over `A[1/n]` are families of vectors over the `Bₖ[1/n]`, if `A` is the product of the
`Bₖ`. -/
private theorem bijective_compLeft_awayNatCastMap (hf : Function.Bijective (RingHom.pi f)) :
    Function.Bijective fun (v : ι → Localization.Away (n : A)) k ↦
      (Localization.awayNatCastMap n (f k)).compLeft ι v := by
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ι
  constructor
  · refine fun v w h ↦ funext fun i ↦ ?_
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (n : A) (v i - w i)
    have ha' : a = 0 := hf.injective <| funext fun k ↦
      FaithfulSMul.algebraMap_injective (B k) (Localization.Away (n : B k)) <| by
        have h1 := congrArg (Localization.awayNatCastMap n (f k)) ha
        have h2 : Localization.awayNatCastMap n (f k) (v i) =
          Localization.awayNatCastMap n (f k) (w i) := congrFun (congrFun h k) i
        simpa [h2] using h1.symm
    rw [ha', map_zero, ((IsLocalization.Away.algebraMap_isUnit (n : A)).pow m).mul_left_eq_zero,
      sub_eq_zero] at ha
    exact ha
  · intro w
    choose m b hb using fun k i ↦ IsLocalization.Away.surj (n : B k) (w k i)
    let M := ∑ k, ∑ i, m k i
    have hM (k : κ) (i : ι) : m k i ≤ M :=
      (Finset.single_le_sum (f := m k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun k ↦ ∑ i, m k i) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ k))
    choose a ha using fun i ↦ hf.surjective fun k ↦ (n : B k) ^ (M - m k i) * b k i
    refine ⟨fun i ↦ IsLocalization.Away.invSelf (n : A) ^ M * algebraMap A _ (a i),
      funext fun k ↦ funext fun i ↦ ?_⟩
    have hu : algebraMap (B k) (Localization.Away (n : B k)) n *
      IsLocalization.Away.invSelf (n : B k) = 1 := IsLocalization.Away.mul_invSelf _
    have ha' : f k (a i) = (n : B k) ^ (M - m k i) * b k i := congrFun (ha i) k
    have hpow : (algebraMap (B k) (Localization.Away (n : B k)) n) ^ (M - m k i) *
        (algebraMap (B k) (Localization.Away (n : B k)) n) ^ m k i =
        (algebraMap (B k) (Localization.Away (n : B k)) n) ^ M := by
      rw [← pow_add, Nat.sub_add_cancel (hM k i)]
    calc _ = IsLocalization.Away.invSelf (n : B k) ^ M *
          algebraMap (B k) (Localization.Away (n : B k)) (f k (a i)) := by simp
      _ = (algebraMap (B k) (Localization.Away (n : B k)) n *
          IsLocalization.Away.invSelf (n : B k)) ^ M * w k i := by
        rw [ha', map_mul, map_pow, ← hb, mul_pow, ← hpow]
        ring
      _ = w k i := by rw [hu, one_pow, one_mul]

end Comparison

/-- A finite product of finite projective modules `M k` over the factors `B k` of a finite product
decomposition `A ≃ ∏ B k` is finite projective over `A`. -/
private theorem finite_and_projective_pi [Finite κ] [∀ k, Algebra A (B k)]
    (hf : Function.Bijective (RingHom.pi fun k ↦ algebraMap A (B k))) (M : κ → Type*)
    [∀ k, AddCommGroup (M k)] [∀ k, Module A (M k)] [∀ k, Module (B k) (M k)]
    [∀ k, IsScalarTower A (B k) (M k)] [∀ k, Module.Finite (B k) (M k)]
    [∀ k, Module.Projective (B k) (M k)] :
    Module.Finite A (∀ k, M k) ∧ Module.Projective A (∀ k, M k) := by
  classical
  have := Fintype.ofFinite κ
  let e : A ≃ₗ[A] ∀ k, B k := .ofBijective (LinearMap.pi fun k ↦ Algebra.linearMap A (B k)) hf
  -- Each factor `B k` is a direct summand of `A`.
  have (k : κ) : Module.Projective A (B k) :=
    .of_split (e.symm.toLinearMap ∘ₗ LinearMap.single A B k)
      (LinearMap.proj k ∘ₗ e.toLinearMap) (by ext; simp)
  have (k : κ) : Module.Finite A (B k) :=
    .of_surjective (LinearMap.proj k ∘ₗ e.toLinearMap)
      ((Function.surjective_eval k).comp e.surjective)
  have (k : κ) : Module.Finite A (M k) := .trans (B k) _
  have (k : κ) : Module.Projective A (M k) := .trans A (B k) _
  exact ⟨inferInstance, .of_equiv (DirectSum.linearEquivFunOnFintype A κ _)⟩

variable [Finite ι] [Finite κ] [∀ k, FaithfulSMul (B k) (Localization.Away (n : B k))]

/-- If `f k : A →+* B k` identify `A` with a finite product, a vector lies in a lattice `Λ` over `A`
exactly when each of its components lies in the base change of `Λ` to `B k`. -/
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
    have : RingHomSurjective (f k) := ⟨fun b ↦ (hf.surjective (Pi.single k b)).imp fun a ha ↦ by
      simpa using congrFun ha k⟩
    have hk := h k
    rwa [← hc, ← mem_toSubmodule, toSubmodule_awayNatCastBaseChange,
      ← Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap, ← coe_toSubmodule,
      ← Submodule.map_coe, Submodule.span_eq] at hk
  choose w hw hwv using himage
  choose s hs using fun k ↦ hf.surjective (Pi.single k 1)
  have hs' (k l : κ) : f l (s k) = Pi.single (M := B) k 1 l := congrFun (hs k) l
  have hsum : v = ∑ k, s k • w k := by
    refine (bijective_compLeft_awayNatCastMap (n := n) (ι := ι) hf).injective <| funext fun l ↦ ?_
    simp only [← hc]
    rw [map_sum, Finset.sum_eq_single l]
    · rw [map_smulₛₗ, hs', Pi.single_eq_same, one_smul, hwv]
    · intro k _ hk
      rw [map_smulₛₗ, hs', Pi.single_eq_of_ne hk.symm, zero_smul]
    · simp
  rw [hsum]
  exact sum_mem fun k _ ↦ SMulMemClass.smul_mem _ (hw k)

/-- The lattice over `A` with given components over the factors `Bₖ`. -/
private theorem exists_forall_mem_iff (hf : Function.Bijective (RingHom.pi f))
    (Λ : ∀ k, ProjectiveLattice (B k) (Localization.Away (n : B k))
      (ι → Localization.Away (n : B k))) :
    ∃ Λ₀ : ProjectiveLattice A (Localization.Away (n : A)) (ι → Localization.Away (n : A)),
      ∀ v, v ∈ Λ₀ ↔ ∀ k, (Localization.awayNatCastMap n (f k)).compLeft ι v ∈ Λ k := by
  classical
  have := Fintype.ofFinite κ
  have hb := bijective_compLeft_awayNatCastMap (n := n) (ι := ι) hf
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
  obtain ⟨_, _⟩ := finite_and_projective_pi hf fun k ↦ (Λ k).toSubmodule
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

/-- **Lattices over a finite product.** If `f k : A →+* B k` identify `A` with a finite product,
every family of lattices over the `B k` is the family of base changes of a unique lattice over
`A`. -/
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
    obtain ⟨v, hv⟩ := (bijective_compLeft_awayNatCastMap (n := n) (ι := ι) hf).surjective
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

end TauCeti.ProjectiveLattice
