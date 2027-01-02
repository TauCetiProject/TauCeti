/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.HalfTransfer.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.H1
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# The half transfer in relative homology

Let `E` be a number field with a CM type `Φ`, such that complex conjugation commutes with the action
of `Aut(ℂ)` on the complex embeddings of `E` (`TauCeti.CMType.StarCompCommute`). Let `H / E` be a
normal extension, `F` a subfield of `E`, and `M` a representation of `G = Gal(H/F)` on which
`Gal(H/E)` acts trivially. Let `ι` be a complex embedding of `H` whose complex conjugation is
induced by an element `c` of `G`, and let `C` be a subgroup of `G` containing `c`. Then
`γ ↦ [γ] ⊗ m` is additive on `Gal(H/E)`, with values in the homology `H₁(G, C; M)` relative to `C`,
in its bar presentation `TauCeti.RelativeBarH1`. This file computes the image of Tate's half
transfer `F_Φ(σ) = ∏_{φ ∈ Φ} w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` under this homomorphism, for `σ ∈ Aut(ℂ)`
inducing an element `s` of `G` through `ι`, that is, `σ ∘ ι = ι ∘ s`.

If the embeddings `φ` in `Φ` are also induced by elements `g_φ` of `G` through `ι`, for instance
because `F = ℚ` and `H / ℚ` is normal, then

`[F_Φ(σ)] ⊗ m = [s] ⊗ ∑_{φ ∈ Φ} g_φ • m`.

Indeed, every extension `w φ` is then of the form `ι ∘ a_φ` with `a_φ ∈ G`, and the cocycle relation
writes the left side as the right side plus `∑_{φ ∈ Φ} [a_φ] ⊗ m` minus `∑_{φ ∈ σΦ} [a_φ] ⊗ m`. The
element belonging to the conjugate of `φ` is `c a_φ`, and `[c a_φ] ⊗ m = [a_φ] ⊗ m` since `c ∈ C`.
So the two sums agree.

If only one embedding `φ` in `Φ` is known to be induced by an element `g` of `G`, and `Φ'` arises
from `Φ` by replacing `φ` by its conjugate, then

`[F_Φ(σ)] ⊗ m - [F_Φ'(σ)] ⊗ m = [s] ⊗ (g • m - c • g • m)`.

This applies to the restriction of `ι` to `E`, with `g = 1`. Hence the classes `[F_Φ(σ)] ⊗ m` and
`[F_Φ'(σ)] ⊗ m` generate `H₁(G, C; M)` when `c - 1` is surjective on `M`, and here `H / F` need not
be normal.

`TauCeti.NumberTheory.NumberField.CMType.HalfTransfer.Cyclotomic` specializes these results to
powers of the cyclotomic character.

## Main results

* `TauCeti.CMType.toAdd_halfTransfer_mkHom`: the formula for `[F_Φ(σ)] ⊗ m`.
* `TauCeti.CMType.toAdd_halfTransfer_mkHom_sub_flipPair`: the difference for two types which differ
  at one place.
* `TauCeti.CMType.exists_toAdd_halfTransfer_mkHom_sub_flipPair_eq`: every class `[s] ⊗ (m - c • m)`
  is such a difference.
* `TauCeti.CMType.span_toAdd_halfTransfer_mkHom_eq_top`: the classes for two such types generate
  `H₁(G, C; M)` if `c - 1` is surjective on `M`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §§7.2–7.3, equations (7.12)–(7.19).
-/

public noncomputable section

open NumberField NumberField.ComplexEmbedding

universe u v w

namespace TauCeti.CMType

variable {k : Type u} [CommRing k] {F E : Type*} {H : Type v} [Field F] [Field E] [Field H]
  [Algebra F E] [Algebra F H] [Algebra E H] [IsScalarTower F E H] [Normal E H]
  {C : Subgroup Gal(H/F)} {M : Rep.{w} k Gal(H/F)}

omit [Normal E H] in
/-- If `a` induces the extension `w φ` and `g` induces `φ` through `ι`, then `a` and `g` act in the
same way on a representation on which `Gal(H/E)` acts trivially. -/
private theorem ρ_eq_of_comp_eq (hM : ∀ γ : Gal(H/E), M.ρ (AlgEquiv.restrictScalarsHom F γ) = 1)
    {w : StarLift E H} {ι : H →+* ℂ} {a g : Gal(H/F)} {φ : E →+* ℂ} (ha : ι.comp a = w φ)
    (hg : (ι.comp g).comp (algebraMap E H) = φ) : M.ρ a = M.ρ g :=
  MonoidHom.map_eq_map_of_restrictScalarsHom_eq_one M.ρ hM fun x ↦ ι.injective <|
    calc ι (a (algebraMap E H x)) = w φ (algebraMap E H x) := RingHom.congr_fun ha _
      _ = φ x := w.apply_algebraMap φ x
      _ = ι (g (algebraMap E H x)) := (RingHom.congr_fun hg x).symm

/-- The cocycle relation for the class of `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ`, if `σ`, `w φ` and `w (σ ∘ φ)` are
induced by `s`, `a` and `a'`. -/
private theorem mk_restrictScalarsHom_diff
    (hM : ∀ γ : Gal(H/E), M.ρ (AlgEquiv.restrictScalarsHom F γ) = 1) {w : StarLift E H}
    {ι : H →+* ℂ} {σ : RingAut ℂ} {s a a' : Gal(H/F)} (hs : ι.comp s = (σ : ℂ →+* ℂ).comp ι)
    {φ : E →+* ℂ} (ha : ι.comp a = w φ) (ha' : ι.comp a' = w ((σ : ℂ →+* ℂ).comp φ)) :
    RelativeBarH1.mk C M (AlgEquiv.restrictScalarsHom F (w.diff σ φ)) =
      RelativeBarH1.mk C M s ∘ₗ M.ρ a + RelativeBarH1.mk C M a - RelativeBarH1.mk C M a' := by
  have hmul : a' * AlgEquiv.restrictScalarsHom F (w.diff σ φ) = s * a :=
    AlgEquiv.ext fun x ↦ ι.injective <| by
      have h (y : H) : ι (a y) = w φ y := RingHom.congr_fun ha y
      have h' (y : H) : ι (a' y) = w ((σ : ℂ →+* ℂ).comp φ) y := RingHom.congr_fun ha' y
      have hs' (y : H) : ι (s y) = σ (ι y) := RingHom.congr_fun hs y
      simp [h, h', hs']
  refine LinearMap.ext fun m ↦ ?_
  have h := RelativeBarH1.mk_mul_apply (H := C) (M := M) a'
    (AlgEquiv.restrictScalarsHom F (w.diff σ φ)) m
  rw [hmul, RelativeBarH1.mk_mul_apply, hM, one_apply_eq_self] at h
  simp [h]

variable [StarCompCommute E]

/-- The class of the half transfer is the sum of the classes of the elements
`w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ`. -/
private theorem toAdd_halfTransfer_mkHom_eq_sum [Fintype (InfinitePlace E)] (Φ : CMType E)
    (hM : ∀ γ : Gal(H/E), M.ρ (AlgEquiv.restrictScalarsHom F γ) = 1) (σ : RingAut ℂ)
    (w : StarLift E H) :
    (Φ.halfTransfer (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom F) hM) σ).toAdd =
      ∑ v, RelativeBarH1.mk C M (AlgEquiv.restrictScalarsHom F (w.diff σ (Φ.embedding v))) := by
  simp only [Φ.halfTransfer_eq_prod _ σ w, toAdd_prod, RelativeBarH1.mkHom_apply, toAdd_ofAdd]

/-- **The half transfer in relative homology.** Let `Gal(H/E)` act trivially on the representation
`M` of `Gal(H/F)`, let `σ ∈ Aut(ℂ)` induce `s ∈ Gal(H/F)` through the embedding `ι`, and let `g v`
be elements of `Gal(H/F)` inducing the embeddings of the CM type `Φ` of `E`. In the homology
relative to a subgroup containing the complex conjugation of `ι`, the class `[F_Φ(σ)] ⊗ m` of the
half transfer is `[s] ⊗ ∑ v, g v • m`. -/
theorem toAdd_halfTransfer_mkHom [Fintype (InfinitePlace E)] (Φ : CMType E)
    (hM : ∀ γ : Gal(H/E), M.ρ (AlgEquiv.restrictScalarsHom F γ) = 1)
    {ι : H →+* ℂ} {c : Gal(H/F)} (hc : IsConj ι c) (hcC : c ∈ C)
    {σ : RingAut ℂ} {s : Gal(H/F)} (hs : ι.comp s = (σ : ℂ →+* ℂ).comp ι)
    {g : InfinitePlace E → Gal(H/F)}
    (hg : ∀ v, (ι.comp (g v)).comp (algebraMap E H) = Φ.embedding v) :
    (Φ.halfTransfer (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom F) hM) σ).toAdd =
      RelativeBarH1.mk C M s ∘ₗ ∑ v, M.ρ (g v) := by
  obtain ⟨w⟩ := StarLift.nonempty (H := H) Φ
  choose a ha using w.exists_comp_eq_of_forall_mem Φ hc fun φ hφ ↦
    ⟨g (.mk φ), by rw [hg, Φ.embedding_mk hφ]⟩
  have hstar (φ : E →+* ℂ) : a (star φ) = c * a φ := AlgEquiv.ext fun x ↦ ι.injective <|
    RingHom.congr_fun ((ha _).trans (w.comp_mul_eq_star hc (ha φ)).symm) x
  have hρ (v : InfinitePlace E) : M.ρ (a (Φ.embedding v)) = M.ρ (g v) :=
    ρ_eq_of_comp_eq hM (ha _) (hg v)
  -- `[a φ] ⊗ m` is invariant under conjugation, so it has the same sum over `σΦ` and over `Φ`.
  have hcancel := Φ.sum_embedding_comp_eq_of_forall_star σ (F := fun φ ↦ RelativeBarH1.mk C M (a φ))
    fun φ ↦ LinearMap.ext fun m ↦ by rw [hstar, RelativeBarH1.mk_mul_apply_of_mem_left hcC]
  simp only [Φ.toAdd_halfTransfer_mkHom_eq_sum hM σ w,
    mk_restrictScalarsHom_diff hM hs (ha _) (ha _), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hcancel, add_sub_cancel_right, hρ, ← LinearMap.compRight_apply k, ← map_sum]

variable [Finite (InfinitePlace E)]

/-- **The half transfers of two types differing at one place.** Let `Gal(H/E)` act trivially on the
representation `M` of `Gal(H/F)`, let `σ ∈ Aut(ℂ)` induce `s ∈ Gal(H/F)` through the embedding `ι`,
and let `c` be the complex conjugation of `ι`. Let the embedding `φ` in the CM type `Φ` of `E` be
induced by `g ∈ Gal(H/F)` through `ι`, and let `Φ'` be obtained from `Φ` by replacing `φ` by its
conjugate. In the homology relative to a subgroup containing `c`,
`[F_Φ(σ)] ⊗ m - [F_Φ'(σ)] ⊗ m = [s] ⊗ (g • m - c • g • m)`. Here, in contrast to
`TauCeti.CMType.toAdd_halfTransfer_mkHom`, the other embeddings of `E` need not be induced by
automorphisms of `H`. -/
theorem toAdd_halfTransfer_mkHom_sub_flipPair (Φ : CMType E)
    (hM : ∀ γ : Gal(H/E), M.ρ (AlgEquiv.restrictScalarsHom F γ) = 1)
    {ι : H →+* ℂ} {c : Gal(H/F)} (hc : IsConj ι c) (hcC : c ∈ C)
    {σ : RingAut ℂ} {s : Gal(H/F)} (hs : ι.comp s = (σ : ℂ →+* ℂ).comp ι)
    {φ : E →+* ℂ} (hφ : φ ∈ Φ) {g : Gal(H/F)} (hg : (ι.comp g).comp (algebraMap E H) = φ) :
    (Φ.halfTransfer (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom F) hM) σ).toAdd -
        ((Φ.flipPair φ).halfTransfer
          (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom F) hM) σ).toAdd =
      RelativeBarH1.mk C M s ∘ₗ (1 - M.ρ c) ∘ₗ M.ρ g := by
  have := Fintype.ofFinite (InfinitePlace E)
  obtain ⟨w⟩ := StarLift.nonempty (H := H) Φ
  obtain ⟨a, ha⟩ := w.exists_comp_eq hg
  obtain ⟨a', ha'⟩ := w.exists_comp_eq (ι := ι) (g := s * g) (φ := (σ : ℂ →+* ℂ).comp φ) <| by
    rw [AlgEquiv.toRingHom_mul, ← RingHom.comp_assoc, hs, ← hg]
    simp only [RingHom.comp_assoc]
  have hρ : M.ρ a = M.ρ g := ρ_eq_of_comp_eq hM ha hg
  have hinv (g : Gal(H/F)) : RelativeBarH1.mk C M (c * g) = RelativeBarH1.mk C M g :=
    LinearMap.ext fun m ↦ by rw [RelativeBarH1.mk_mul_apply_of_mem_left hcC]
  have hdiff := mk_restrictScalarsHom_diff (C := C) hM hs ha ha'
  have hdiff' := mk_restrictScalarsHom_diff (C := C) hM hs (w.comp_mul_eq_star hc ha)
    ((w.comp_mul_eq_star hc ha').trans (by rw [StarCompCommute.star_comp]))
  have h := Φ.sum_embedding_add_apply_star hφ fun φ ↦
    RelativeBarH1.mk C M (AlgEquiv.restrictScalarsHom F (w.diff σ φ))
  rw [toAdd_halfTransfer_mkHom_eq_sum _ hM σ w, toAdd_halfTransfer_mkHom_eq_sum _ hM σ w,
    sub_eq_sub_iff_add_eq_add.2 (h.trans (add_comm _ _)), hdiff, hdiff']
  ext m
  simp [hinv, hρ]

/-- **Differences of half transfers.** Let `Φ` contain the restriction of the embedding `ι` of `H`
to `E`, let `Φ'` be obtained from `Φ` by replacing it by its conjugate, and let `c` be the complex
conjugation of `ι`. Every `s ∈ Gal(H/F)` is induced through `ι` by some `σ ∈ Aut(ℂ)`, and then
`[F_Φ(σ)] ⊗ m - [F_Φ'(σ)] ⊗ m = [s] ⊗ (m - c • m)` in the homology relative to a subgroup containing
`c`. -/
theorem exists_toAdd_halfTransfer_mkHom_sub_flipPair_eq (Φ : CMType E)
    (hM : ∀ γ : Gal(H/E), M.ρ (AlgEquiv.restrictScalarsHom F γ) = 1)
    {ι : H →+* ℂ} (hΦ : ι.comp (algebraMap E H) ∈ Φ) {c : Gal(H/F)} (hc : IsConj ι c) (hcC : c ∈ C)
    (s : Gal(H/F)) :
    ∃ σ : RingAut ℂ, ι.comp s = (σ : ℂ →+* ℂ).comp ι ∧
      (Φ.halfTransfer (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom F) hM) σ).toAdd -
          ((Φ.flipPair (ι.comp (algebraMap E H))).halfTransfer
            (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom F) hM) σ).toAdd =
        RelativeBarH1.mk C M s ∘ₗ (1 - M.ρ c) := by
  let : Algebra H ℂ := ι.toAlgebra
  obtain ⟨σ, hσ⟩ := (s : H ≃+* H).exists_ringEquiv_apply_algebraMap (Ω := ℂ)
  have hσ' (x : H) : σ (ι x) = ι (s x) := by
    simpa only [RingHom.algebraMap_toAlgebra, AlgEquiv.coe_toRingEquiv] using hσ x
  have hs : ι.comp s = (σ : ℂ →+* ℂ).comp ι := RingHom.ext fun x ↦ by simp [hσ']
  refine ⟨σ, hs, (Φ.toAdd_halfTransfer_mkHom_sub_flipPair hM hc hcC hs hΦ (g := 1) ?_).trans ?_⟩
  · exact RingHom.ext fun _ ↦ by simp
  · rw [map_one, Module.End.one_eq_id, LinearMap.comp_id]

/-- **The half transfers of two CM types generate relative homology.** Let `Gal(H/E)` act trivially
on the representation `M` of `Gal(H/F)`, let `c` be the complex conjugation of the embedding `ι` of
`H`, and suppose that `c - 1` maps `M` onto itself, for instance that `c` acts as `-1` and `2` is
invertible. Let `Φ'` be obtained from the CM type `Φ` by exchanging its choice in the conjugate pair
of the restriction of `ι` to `E`. Then the classes `[F_Φ(σ)] ⊗ m` and `[F_Φ'(σ)] ⊗ m`, for all
`σ ∈ Aut(ℂ)` and all `m`, span the homology of `Gal(H/F)` relative to any subgroup containing `c`.
-/
theorem span_toAdd_halfTransfer_mkHom_eq_top (Φ : CMType E)
    (hM : ∀ γ : Gal(H/E), M.ρ (AlgEquiv.restrictScalarsHom F γ) = 1)
    {ι : H →+* ℂ} {c : Gal(H/F)} (hc : IsConj ι c) (hcC : c ∈ C)
    (hcM : Function.Surjective fun m ↦ M.ρ c m - m) :
    Submodule.span k {x : RelativeBarH1 C M |
      ∃ Ψ ∈ ({Φ, Φ.flipPair (ι.comp (algebraMap E H))} : Set (CMType E)),
        ∃ (σ : RingAut ℂ) (m : M.V), (Ψ.halfTransfer
          (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom F) hM) σ).toAdd m = x} = ⊤ := by
  -- The statement is symmetric in the two types, and one of them contains the restriction of `ι`.
  wlog hΦ : ι.comp (algebraMap E H) ∈ Φ generalizing Φ
  · simpa only [flipPair_flipPair, Set.pair_comm] using
      this (Φ.flipPair (ι.comp (algebraMap E H))) (mem_flipPair_self.2 hΦ)
  rw [eq_top_iff, ← RelativeBarH1.iSup_range_mk C M]
  refine iSup_le fun s ↦ ?_
  rintro _ ⟨m, rfl⟩
  obtain ⟨σ, -, h⟩ := Φ.exists_toAdd_halfTransfer_mkHom_sub_flipPair_eq hM hΦ hc hcC s
  obtain ⟨m, rfl⟩ := hcM m
  have h' : RelativeBarH1.mk C M s (M.ρ c m - m) =
      -(RelativeBarH1.mk C M s ∘ₗ (1 - M.ρ c)) m := by simp
  beta_reduce
  rw [h', ← h]
  exact neg_mem (sub_mem (Submodule.subset_span ⟨Φ, .inl rfl, σ, m, rfl⟩)
    (Submodule.subset_span ⟨_, .inr rfl, σ, m, rfl⟩))

end TauCeti.CMType
