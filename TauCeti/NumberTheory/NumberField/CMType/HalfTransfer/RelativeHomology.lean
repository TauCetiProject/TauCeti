/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.HalfTransfer.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.CMType.PowerSum
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.H1
import TauCeti.Data.ZMod.Two
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.NumberTheory.NumberField.Cyclotomic.InfinitePlace.PrimitiveRoot

/-!
# The half transfer in relative homology

Let `H / ℚ` be a Galois extension with a complex embedding `ι`, `G = Gal(H/ℚ)` and `c ∈ G` the
complex conjugation of `ι`. Let `E` be a subfield of `H` over which `H` is Galois, with a CM type
`Φ`, and let `M` be a representation of `G` on which `Gal(H/E)` acts trivially. Then
`γ ↦ [γ] ⊗ m` is additive on `Gal(H/E)`, with values in the homology `H₁(G, C; M)` relative to a
subgroup `C` containing `c`, in its bar presentation `TauCeti.RelativeBarH1`. This file computes the
image of Tate's half transfer `F_Φ(σ) = ∏_{φ ∈ Φ} w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` under this homomorphism. If
`σ` induces `s ∈ G` and `g_φ ∈ G` induces the embedding `φ` of `E`, then

`[F_Φ(σ)] ⊗ m = [s] ⊗ ∑_{φ ∈ Φ} g_φ • m`.

Indeed, the cocycle relation writes the left side as the right side plus `∑_{φ ∈ Φ} [w φ] ⊗ m` minus
`∑_{φ ∈ σΦ} [w φ] ⊗ m`. Since `[c] ⊗ m = 0`, the class `[w φ] ⊗ m` is the same for `φ` and for its
conjugate, so the two sums agree.

If `E` contains a primitive `q`-th root of unity and `G` acts on `M` through the `i`-th power of the
cyclotomic character modulo `q`, as on the Tate twist `μ_q^{⊗ i}`, the sum is multiplication by the
power sum `∑_{a ∈ Φ} a ^ i` of the exponents of `Φ`.

If `Φ'` arises from `Φ` by replacing the restriction of `ι` by its conjugate, then

`[F_Φ(σ)] ⊗ m - [F_Φ'(σ)] ⊗ m = [s] ⊗ (m - c • m)`,

so the classes `[F_Φ(σ)] ⊗ m` generate `H₁(G, C; M)` when `1 - c` is surjective on `M`. This applies
to the `i`-th power of the cyclotomic character if `q` and `i` are odd, since then `c` acts as `-1`
and `2` is invertible. It follows that a linear map out of `H₁(G, C; M)` is determined by its
values on these classes.

In the work of Feng, Galatius and Venkatesh, `H` is the `p`-Hilbert class field of `E = ℚ(ζ_q)` and
`i = 2k - 1`. The inverse of `F_Φ(σ)` is the ideal class by which `σ` translates abelian varieties
with complex multiplication of type `Φ`, and the formulas here identify the cocycle of the extension
`KSp_{4k-2}(ℤ; ℤ/q)` of `μ_q^{⊗ (2k-1)}` from its values on the classes of such varieties.

## Main results

* `TauCeti.CMType.toAdd_halfTransfer_mkHom`: the formula for `[F_Φ(σ)] ⊗ m`.
* `TauCeti.CMType.toAdd_halfTransfer_mkHom_apply`: the formula for powers of the cyclotomic
  character, `[F_Φ(σ)] ⊗ m = (∑_{a ∈ Φ} a ^ i) • [s] ⊗ m`.
* `TauCeti.CMType.toAdd_halfTransfer_mkHom_sub_compl_singleton`: the difference for two types which
  differ at one place.
* `TauCeti.CMType.span_toAdd_halfTransfer_mkHom_eq_top`: the classes for two such types generate
  `H₁(G, C; M)` if `1 - c` is surjective on `M`.
* `IsPrimitiveRoot.span_toAdd_halfTransfer_mkHom_eq_top`: these classes generate `H₁(G, C; M)` for
  powers of the cyclotomic character, if `q` and `i` are odd.
* `IsPrimitiveRoot.eq_of_forall_map_cyclotomicPowerSum_smul`: a linear map out of `H₁(G, C; M)` is
  determined by its values on the classes `[s] ⊗ (∑_{a ∈ Φ} a ^ i) • m`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §§7.2–7.3, equations (7.12)–(7.19).
-/

public noncomputable section

open NumberField NumberField.ComplexEmbedding

universe u v w

namespace TauCeti.CMType

variable {E : Type*} {H : Type v} [Field E] [Field H] [Algebra ℚ E] [Algebra ℚ H] [Algebra E H]
  [IsScalarTower ℚ E H]

section General

variable {k : Type u} [CommRing k] [IsGalois E H] {C : Subgroup Gal(H/ℚ)} {M : Rep.{w} k Gal(H/ℚ)}

/-- If `Gal(H/E)` acts trivially on `M`, the action of `g ∈ Gal(H/ℚ)` on `M` depends only on the
restriction of `g` to `E`. -/
private theorem ρ_eq_of_comp_algebraMap_eq
    (hM : ∀ γ : Gal(H/E), M.ρ (AlgEquiv.restrictScalarsHom ℚ γ) = 1) {ι : H →+* ℂ}
    {g g' : Gal(H/ℚ)}
    (h : (ι.comp g).comp (algebraMap E H) = (ι.comp g').comp (algebraMap E H)) :
    M.ρ g = M.ρ g' := by
  obtain ⟨γ, hγ⟩ := exists_comp_symm_eq_of_comp_eq (k := E) _ _ h
  have : g' = g * AlgEquiv.restrictScalarsHom ℚ γ.symm :=
    AlgEquiv.ext fun x ↦ ι.injective <| by simpa using (RingHom.congr_fun hγ x).symm
  rw [this, map_mul, hM, mul_one]

omit [Field E] [Algebra ℚ E] [Algebra E H] [IsScalarTower ℚ E H] in
/-- Every automorphism of `H` is induced by an automorphism of `ℂ` through `ι`. -/
private theorem exists_ringAut_comp_eq (ι : H →+* ℂ) (s : Gal(H/ℚ)) :
    ∃ σ : RingAut ℂ, ι.comp s = (σ : ℂ →+* ℂ).comp ι := by
  let : Algebra H ℂ := ι.toAlgebra
  obtain ⟨σ, hσ⟩ := (s : H ≃+* H).exists_ringEquiv_apply_algebraMap (Ω := ℂ)
  exact ⟨σ, RingHom.ext fun x ↦ (hσ x).symm⟩

omit [Algebra ℚ E] [IsScalarTower ℚ E H] [IsGalois E H] in
/-- If `a` induces the chosen extension of `φ` through `ι`, and `c` induces complex conjugation,
then `c * a` induces the chosen extension of the conjugate of `φ`. -/
private theorem comp_mul_eq_starLift_star {w : StarLift E H} {ι : H →+* ℂ} {c a : Gal(H/ℚ)}
    (hc : IsConj ι c) {φ : E →+* ℂ} (ha : ι.comp a = w φ) :
    ι.comp (c * a : Gal(H/ℚ)) = w (star φ) := by
  rw [w.map_star, ← ha]
  exact RingHom.ext fun x ↦ by simp [hc.eq]

/-- The cocycle relation for the class of `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ`, if `σ`, `w φ` and `w (σ ∘ φ)` are
induced by `s`, `a` and `a'`. -/
private theorem mk_restrictScalarsHom_diff
    (hM : ∀ γ : Gal(H/E), M.ρ (AlgEquiv.restrictScalarsHom ℚ γ) = 1) {w : StarLift E H}
    {ι : H →+* ℂ} {σ : RingAut ℂ} {s a a' : Gal(H/ℚ)} (hs : ι.comp s = (σ : ℂ →+* ℂ).comp ι)
    {φ : E →+* ℂ} (ha : ι.comp a = w φ) (ha' : ι.comp a' = w ((σ : ℂ →+* ℂ).comp φ)) :
    RelativeBarH1.mk C M (AlgEquiv.restrictScalarsHom ℚ (w.diff σ φ)) =
      RelativeBarH1.mk C M s ∘ₗ M.ρ a + RelativeBarH1.mk C M a - RelativeBarH1.mk C M a' := by
  have hmul : a' * AlgEquiv.restrictScalarsHom ℚ (w.diff σ φ) = s * a :=
    AlgEquiv.ext fun x ↦ ι.injective <| by
      have h (y : H) : ι (a y) = w φ y := RingHom.congr_fun ha y
      have h' (y : H) : ι (a' y) = w ((σ : ℂ →+* ℂ).comp φ) y := RingHom.congr_fun ha' y
      have hs' (y : H) : ι (s y) = σ (ι y) := RingHom.congr_fun hs y
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h', hs', h,
        AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_apply, w.apply_diff_apply]
  refine LinearMap.ext fun m ↦ ?_
  have h := RelativeBarH1.mk_mul_apply (H := C) (M := M) a'
    (AlgEquiv.restrictScalarsHom ℚ (w.diff σ φ)) m
  rw [hmul, RelativeBarH1.mk_mul_apply, hM, one_apply_eq_self] at h
  simp [h]

/-- If the embeddings of a CM type `Φ` of `E`, and the complex conjugation of `ι`, are induced by
elements of `Gal(H/ℚ)` through `ι`, then so are all embeddings of `H` occurring in a choice of
extensions. -/
private theorem exists_comp_eq_starLift (Φ : CMType E) (w : StarLift E H) {ι : H →+* ℂ}
    {c : Gal(H/ℚ)} (hc : IsConj ι c) {g : InfinitePlace E → Gal(H/ℚ)}
    (hg : ∀ v, (ι.comp (g v)).comp (algebraMap E H) = Φ.embedding v) (φ : E →+* ℂ) :
    ∃ a : Gal(H/ℚ), ι.comp a = w φ := by
  have key {φ : E →+* ℂ} (hφ : φ ∈ Φ) : ∃ a : Gal(H/ℚ), ι.comp a = w φ := by
    obtain ⟨γ, hγ⟩ := exists_comp_symm_eq_of_comp_eq (k := E) (ι.comp (g (.mk φ))) (w φ)
      (by rw [hg, Φ.embedding_mk hφ, StarLift.comp_algebraMap])
    exact ⟨g (.mk φ) * AlgEquiv.restrictScalarsHom ℚ γ.symm,
      RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hγ x⟩
  by_cases hφ : φ ∈ Φ
  · exact key hφ
  · obtain ⟨a, ha⟩ := key ((Φ.star_mem_iff φ).2 hφ)
    exact ⟨c * a, by rw [comp_mul_eq_starLift_star hc ha, star_star]⟩

variable [Fintype (InfinitePlace E)] [StarCompCommute E]

/-- **The half transfer in relative homology.** Let `Gal(H/E)` act trivially on the representation
`M` of `Gal(H/ℚ)`, let `σ ∈ Aut(ℂ)` induce `s ∈ Gal(H/ℚ)` through the embedding `ι`, and let `g v`
be elements of `Gal(H/ℚ)` inducing the embeddings of the CM type `Φ` of `E`. In the homology
relative to a subgroup containing the complex conjugation of `ι`, the class `[F_Φ(σ)] ⊗ m` of the
half transfer is `[s] ⊗ ∑ v, g v • m`. -/
theorem toAdd_halfTransfer_mkHom (Φ : CMType E)
    (hM : ∀ γ : Gal(H/E), M.ρ (AlgEquiv.restrictScalarsHom ℚ γ) = 1)
    {ι : H →+* ℂ} {c : Gal(H/ℚ)} (hc : IsConj ι c) (hcC : c ∈ C)
    {σ : RingAut ℂ} {s : Gal(H/ℚ)} (hs : ι.comp s = (σ : ℂ →+* ℂ).comp ι)
    {g : InfinitePlace E → Gal(H/ℚ)}
    (hg : ∀ v, (ι.comp (g v)).comp (algebraMap E H) = Φ.embedding v) :
    (Φ.halfTransfer (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom ℚ) hM) σ).toAdd =
      RelativeBarH1.mk C M s ∘ₗ ∑ v, M.ρ (g v) := by
  obtain ⟨w⟩ := StarLift.nonempty (H := H) Φ
  choose a ha using Φ.exists_comp_eq_starLift w hc hg
  have hstar (φ : E →+* ℂ) : a (star φ) = c * a φ := AlgEquiv.ext fun x ↦ ι.injective <|
    RingHom.congr_fun ((ha _).trans (comp_mul_eq_starLift_star hc (ha φ)).symm) x
  have hρ (v : InfinitePlace E) : M.ρ (a (Φ.embedding v)) = M.ρ (g v) :=
    ρ_eq_of_comp_algebraMap_eq hM (ι := ι) (by rw [ha, hg, StarLift.comp_algebraMap])
  have hdiff (φ : E →+* ℂ) := mk_restrictScalarsHom_diff (C := C) hM hs (ha φ) (ha _)
  -- `[a φ] ⊗ m` is invariant under conjugation, so it has the same sum over `σΦ` and over `Φ`.
  have hcancel : ∑ v, RelativeBarH1.mk C M (a ((σ : ℂ →+* ℂ).comp (Φ.embedding v))) =
      ∑ v, RelativeBarH1.mk C M (a (Φ.embedding v)) := by
    rw [← Φ.sum_embedding_smul σ fun φ ↦ RelativeBarH1.mk C M (a φ)]
    exact Finset.sum_congr rfl fun v _ ↦ apply_embedding_eq_of_forall_star
      (f := fun φ ↦ RelativeBarH1.mk C M (a φ)) (fun φ ↦ LinearMap.ext fun m ↦ by
        rw [hstar, RelativeBarH1.mk_mul_apply_of_mem_left hcC]) _ _ v
  rw [Φ.halfTransfer_eq_prod _ σ w, toAdd_prod]
  simp only [RelativeBarH1.mkHom_apply, toAdd_ofAdd, hdiff, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hcancel, add_sub_cancel_right, hρ, ← LinearMap.compRight_apply k,
    ← map_sum]

/-- **The half transfers of two types differing at one place.** Let `τ ∈ Φ` be the restriction of
the embedding `ι` of `H`, and let `Φ'` be obtained from `Φ` by replacing `τ` by its conjugate. Then
`[F_Φ(σ)] ⊗ m - [F_Φ'(σ)] ⊗ m = [s] ⊗ (m - c • m)`. Here, in contrast to
`TauCeti.CMType.toAdd_halfTransfer_mkHom`, the other embeddings of `E` need not be induced by
automorphisms of `H`. -/
theorem toAdd_halfTransfer_mkHom_sub_compl_singleton (Φ : CMType E)
    (hM : ∀ γ : Gal(H/E), M.ρ (AlgEquiv.restrictScalarsHom ℚ γ) = 1)
    {ι : H →+* ℂ} {c : Gal(H/ℚ)} (hc : IsConj ι c) (hcC : c ∈ C)
    {σ : RingAut ℂ} {s : Gal(H/ℚ)} (hs : ι.comp s = (σ : ℂ →+* ℂ).comp ι)
    {τ : Φ} (hτ : ι.comp (algebraMap E H) = τ.val) :
    (Φ.halfTransfer (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom ℚ) hM) σ).toAdd -
        ((Φ.equivSet.symm {τ}ᶜ).halfTransfer
          (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom ℚ) hM) σ).toAdd =
      RelativeBarH1.mk C M s ∘ₗ (1 - M.ρ c) := by
  obtain ⟨w⟩ := StarLift.nonempty (H := H) Φ
  obtain ⟨γ, hγ⟩ := exists_comp_symm_eq_of_comp_eq (k := E) ι (w τ) (by simpa using hτ)
  obtain ⟨δ, hδ⟩ := exists_comp_symm_eq_of_comp_eq (k := E) (ι.comp s)
    (w ((σ : ℂ →+* ℂ).comp τ)) (by
      rw [hs, RingHom.comp_assoc, hτ, StarLift.comp_algebraMap])
  have ha : ι.comp (AlgEquiv.restrictScalarsHom ℚ γ.symm) = w τ :=
    RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hγ x
  have ha' : ι.comp (s * AlgEquiv.restrictScalarsHom ℚ δ.symm : Gal(H/ℚ)) =
      w ((σ : ℂ →+* ℂ).comp τ) :=
    RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hδ x
  have hcomm : star ((σ : ℂ →+* ℂ).comp τ) = (σ : ℂ →+* ℂ).comp (star τ.val) :=
    StarCompCommute.star_comp _ _
  have hinv (g : Gal(H/ℚ)) : RelativeBarH1.mk C M (c * g) = RelativeBarH1.mk C M g :=
    LinearMap.ext fun m ↦ by rw [RelativeBarH1.mk_mul_apply_of_mem_left hcC]
  have h := Φ.sum_embedding_add_apply_star τ fun φ ↦
    RelativeBarH1.mk C M (AlgEquiv.restrictScalarsHom ℚ (w.diff σ φ))
  rw [Φ.halfTransfer_eq_prod _ σ w, CMType.halfTransfer_eq_prod _ _ σ w, toAdd_prod, toAdd_prod]
  simp only [RelativeBarH1.mkHom_apply, toAdd_ofAdd]
  rw [sub_eq_sub_iff_add_eq_add.2 (h.trans (add_comm _ _)),
    mk_restrictScalarsHom_diff hM hs ha ha', mk_restrictScalarsHom_diff hM hs
      (comp_mul_eq_starLift_star hc ha) ((comp_mul_eq_starLift_star hc ha').trans (by rw [hcomm])),
    hinv, hinv, map_mul, hM, mul_one, LinearMap.comp_sub]
  exact sub_sub_sub_cancel_right _ _ _ |>.trans (add_sub_add_right_eq_sub _ _ _)

/-- **The half transfers of two CM types generate relative homology.** Let `Gal(H/E)` act trivially
on the representation `M` of `Gal(H/ℚ)`, let `c` be the complex conjugation of the embedding `ι` of
`H`, and suppose that `c - 1` maps `M` onto itself, for instance that `c` acts as `-1` and `2` is
invertible. Let `Φ'` be obtained from the CM type `Φ` by replacing the embedding above the infinite
place of `E` induced by `ι` by its conjugate. Then the classes `[F_Φ(σ)] ⊗ m` and
`[F_Φ'(σ)] ⊗ m`, for all `σ ∈ Aut(ℂ)` and all `m`, span the homology of `Gal(H/ℚ)` relative to any
subgroup containing `c`. -/
theorem span_toAdd_halfTransfer_mkHom_eq_top (Φ : CMType E)
    (hM : ∀ γ : Gal(H/E), M.ρ (AlgEquiv.restrictScalarsHom ℚ γ) = 1)
    {ι : H →+* ℂ} {c : Gal(H/ℚ)} (hc : IsConj ι c) (hcC : c ∈ C)
    (hcM : Function.Surjective fun m ↦ M.ρ c m - m) :
    Submodule.span k {x : RelativeBarH1 C M | ∃ Ψ ∈ ({Φ,
        Φ.equivSet.symm {Φ.equivInfinitePlace.symm (.mk (ι.comp (algebraMap E H)))}ᶜ} :
          Set (CMType E)), ∃ (σ : RingAut ℂ) (m : M.V), (Ψ.halfTransfer
        (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom ℚ) hM) σ).toAdd m = x} = ⊤ := by
  -- Replacing `ι` by its conjugate if necessary, its restriction to `E` lies in `Φ`.
  wlog hΦ : ι.comp (algebraMap E H) ∈ Φ generalizing ι
  · have hstar : (star ι).comp (algebraMap E H) = star (ι.comp (algebraMap E H)) :=
      (RingHom.star_comp_right _ _).symm
    have hc' : IsConj (star ι) c := RingHom.ext fun x ↦ by simp [hc.eq]
    have h := this hc' (by rwa [hstar, Φ.star_mem_iff])
    rwa [hstar, ← ComplexEmbedding.conjugate, InfinitePlace.mk_conjugate_eq] at h
  have hτ : ι.comp (algebraMap E H) =
      (Φ.equivInfinitePlace.symm (.mk (ι.comp (algebraMap E H)))).val := by
    rw [coe_equivInfinitePlace_symm_apply, Φ.embedding_mk hΦ]
  rw [eq_top_iff, ← RelativeBarH1.iSup_range_mk C M]
  refine iSup_le fun s ↦ ?_
  rintro _ ⟨m, rfl⟩
  obtain ⟨σ, hs⟩ := exists_ringAut_comp_eq ι s
  obtain ⟨m, rfl⟩ := hcM m
  have h := LinearMap.congr_fun
    (Φ.toAdd_halfTransfer_mkHom_sub_compl_singleton hM hc hcC hs hτ) m
  have h' : RelativeBarH1.mk C M s (M.ρ c m - m) =
      -(RelativeBarH1.mk C M s ∘ₗ (1 - M.ρ c)) m := by simp
  beta_reduce
  rw [h', ← h]
  exact neg_mem (sub_mem (Submodule.subset_span ⟨Φ, .inl rfl, σ, m, rfl⟩)
    (Submodule.subset_span ⟨_, .inr rfl, σ, m, rfl⟩))

end General

section Cyclotomic

variable {q : ℕ} [NeZero q] {ζ : E} {ξ : ℂ} (hζ : IsPrimitiveRoot ζ q) (hξ : IsPrimitiveRoot ξ q)
  {M : Rep.{w} (ZMod q) Gal(H/ℚ)} {i : ℕ}
  (hM : ∀ (g : Gal(H/ℚ)) (m : M.V), M.ρ g m = (modularCyclotomicCharacter H
    (hζ.map_of_injective (algebraMap E H).injective).card_rootsOfUnity g : ZMod q) ^ i • m)

include hM in
/-- If `E` contains a primitive `q`-th root of unity and `Gal(H/ℚ)` acts on `M` through a power of
the cyclotomic character modulo `q`, then `Gal(H/E)` acts trivially on `M`. -/
theorem _root_.IsPrimitiveRoot.ρ_restrictScalarsHom_eq_one
    (γ : Gal(H/E)) : M.ρ (AlgEquiv.restrictScalarsHom ℚ γ) = 1 := by
  have h := ((hζ.map_of_injective (algebraMap E H).injective).modularCyclotomicCharacter_eq_one_iff
    (AlgEquiv.restrictScalarsHom ℚ γ : H ≃+* H)).2 (γ.commutes ζ)
  ext m
  rw [hM, h]
  simp

omit [Algebra ℚ E] [IsScalarTower ℚ E H] in
include hM in
/-- If `Gal(H/ℚ)` acts on `M` through the `i`-th power of the cyclotomic character modulo `q`, then
complex conjugation acts as `(-1) ^ i`. -/
theorem _root_.IsPrimitiveRoot.ρ_apply_of_isConj {ι : H →+* ℂ} {c : Gal(H/ℚ)} (hc : IsConj ι c)
    (m : M.V) : M.ρ c m = (-1 : ZMod q) ^ i • m := by
  have hζ' := hζ.map_of_injective (algebraMap E H).injective
  have h := hζ'.modularCyclotomicCharacter_eq_neg_one_of_comp_eq_star (ι := ι)
    (σ := (c : H ≃+* H)) (Eq.symm hc)
  rw [hM, h, Units.val_neg, Units.val_one]

omit [Algebra ℚ E] in
include hζ in
/-- At odd level `q ≠ 1` every embedding of `E` lies in a CM type. -/
private theorem _root_.IsPrimitiveRoot.exists_cmType_mem (hq : Odd q) (h1 : q ≠ 1) (φ : E →+* ℂ) :
    ∃ Φ : CMType E, φ ∈ Φ := by
  obtain ⟨Φ⟩ := nonempty_iff_isTotallyComplex.2
    (hζ.isTotallyComplex (by obtain ⟨n, rfl⟩ := hq; omega))
  by_cases h : φ ∈ Φ
  exacts [⟨Φ, h⟩, ⟨star Φ, mem_star.2 h⟩]

variable [Fintype (InfinitePlace E)] [IsGalois E H] [StarCompCommute E] {C : Subgroup Gal(H/ℚ)}

/-- **The half transfer and cyclotomic power sums.** Let `Gal(H/ℚ)` act on `M` through the `i`-th
power of the cyclotomic character modulo `q`, and let `σ ∈ Aut(ℂ)` induce `s ∈ Gal(H/ℚ)` through the
embedding `ι`. In the homology relative to a subgroup containing the complex conjugation of `ι`, the
class `[F_Φ(σ)] ⊗ m` of the half transfer is `[s] ⊗ m` times the sum of the `i`-th powers of the
exponents of `Φ`, relative to the root of unity `ι ζ`. -/
theorem toAdd_halfTransfer_mkHom_apply [Normal ℚ H] (Φ : CMType E)
    {ι : H →+* ℂ} (hι : ι (algebraMap E H ζ) = ξ) {c : Gal(H/ℚ)} (hc : IsConj ι c) (hcC : c ∈ C)
    {σ : RingAut ℂ} {s : Gal(H/ℚ)} (hs : ι.comp s = (σ : ℂ →+* ℂ).comp ι) (m : M.V) :
    (Φ.halfTransfer (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom ℚ)
      (hζ.ρ_restrictScalarsHom_eq_one hM)) σ).toAdd m =
      Φ.cyclotomicPowerSum hζ hξ i • RelativeBarH1.mk C M s m := by
  have : IsGalois ℚ H := ⟨⟩
  have hex (v : InfinitePlace E) : ∃ g : Gal(H/ℚ), (ι.comp g).comp (algebraMap E H) =
      Φ.embedding v := by
    obtain ⟨g, hg⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) ι (lift H (Φ.embedding v))
      (RingHom.ext fun _ ↦ by simp)
    exact ⟨g.symm, by rw [hg, lift_comp_algebraMap]⟩
  choose g hg using hex
  have he : hζ.embeddingExponent hξ (ι.comp (algebraMap E H)) = 1 := by
    rw [IsPrimitiveRoot.embeddingExponent_eq_one_iff, RingHom.comp_apply, hι]
  rw [Φ.toAdd_halfTransfer_mkHom _ hc hcC hs hg, LinearMap.comp_apply, LinearMap.sum_apply,
    cyclotomicPowerSum_eq_finsum, Φ.finsum_mem_eq_sum_embedding fun φ ↦
      (hζ.embeddingExponent hξ φ : ZMod q) ^ i, ← map_smul, Finset.sum_smul]
  refine congrArg _ (Finset.sum_congr rfl fun v _ ↦ ?_)
  have hv := hζ.embeddingExponent_comp_comp hξ ι (g v : H ≃+* H) (algebraMap E H)
  rw [he, mul_one] at hv
  rw [hM, ← hv, ← hg v, RingHom.comp_assoc, AlgEquiv.toRingEquiv_toRingHom]

/-- **The half transfers generate relative homology.** Let `q` and `i` be odd and let `Gal(H/ℚ)`
act on `M` through the `i`-th power of the cyclotomic character modulo `q`. Then the classes
`[F_Φ(σ)] ⊗ m`, for all CM types `Φ` of `E`, all `σ ∈ Aut(ℂ)` and all `m`, span the homology of
`Gal(H/ℚ)` relative to any subgroup containing a complex conjugation. -/
theorem _root_.IsPrimitiveRoot.span_toAdd_halfTransfer_mkHom_eq_top (hq : Odd q) (hi : Odd i)
    {ι : H →+* ℂ} {c : Gal(H/ℚ)} (hc : IsConj ι c) (hcC : c ∈ C) :
    Submodule.span (ZMod q) {x : RelativeBarH1 C M | ∃ (Φ : CMType E) (σ : RingAut ℂ) (m : M.V),
      (Φ.halfTransfer (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom ℚ)
        (hζ.ρ_restrictScalarsHom_eq_one hM)) σ).toAdd m = x} = ⊤ := by
  by_cases h1 : q = 1
  · subst h1
    have := Module.subsingleton (ZMod 1) (RelativeBarH1 C M)
    exact Subsingleton.elim _ _
  obtain ⟨Φ, -⟩ := hζ.exists_cmType_mem hq h1 (ι.comp (algebraMap E H))
  obtain ⟨u, hu⟩ := ZMod.isUnit_two_iff.2 hq
  have hcM : Function.Surjective fun m ↦ M.ρ c m - m := fun m ↦ ⟨-((↑u⁻¹ : ZMod q) • m), by
    beta_reduce
    rw [hζ.ρ_apply_of_isConj hM hc, hi.neg_one_pow, neg_one_smul, neg_neg, sub_neg_eq_add,
      ← two_smul (ZMod q), smul_smul, ← hu, Units.mul_inv, one_smul]⟩
  refine top_le_iff.1 <| (Φ.span_toAdd_halfTransfer_mkHom_eq_top (hζ.ρ_restrictScalarsHom_eq_one hM)
    hc hcC hcM).ge.trans (Submodule.span_mono ?_)
  rintro _ ⟨Ψ, -, σ, m, rfl⟩
  exact ⟨Ψ, σ, m, rfl⟩

/-- **Identification of maps out of relative homology by CM types.** Let `q` and `i` be odd and let
`Gal(H/ℚ)` act on `M` through the `i`-th power of the cyclotomic character modulo `q`. Two linear
maps `f`, `f'` out of the relative homology agree if, for every CM type `Φ` of `E` and every
`σ ∈ Aut(ℂ)` inducing `s ∈ Gal(H/ℚ)`, the value of `f` at `[s] ⊗ S m`, where `S` is the sum of the
`i`-th powers of the exponents of `Φ`, is the value of `f'` at the class `[F_Φ(σ)] ⊗ m` of the half
transfer. -/
theorem _root_.IsPrimitiveRoot.eq_of_forall_map_cyclotomicPowerSum_smul (hq : Odd q) (hi : Odd i)
    {ι : H →+* ℂ} (hι : ι (algebraMap E H ζ) = ξ) {c : Gal(H/ℚ)} (hc : IsConj ι c) (hcC : c ∈ C)
    {T : Type*} [AddCommGroup T] [Module (ZMod q) T] {f f' : RelativeBarH1 C M →ₗ[ZMod q] T}
    (h : ∀ (Φ : CMType E) (σ : RingAut ℂ) (s : Gal(H/ℚ)),
      ι.comp s = (σ : ℂ →+* ℂ).comp ι → ∀ m : M.V,
        f (RelativeBarH1.mk C M s (Φ.cyclotomicPowerSum hζ hξ i • m)) =
          f' ((Φ.halfTransfer (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom ℚ)
            (hζ.ρ_restrictScalarsHom_eq_one hM)) σ).toAdd m)) : f = f' := by
  by_cases h1 : q = 1
  · subst h1
    have := Module.subsingleton (ZMod 1) T
    exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  obtain ⟨Φ, hΦ⟩ := hζ.exists_cmType_mem hq h1 (ι.comp (algebraMap E H))
  obtain ⟨u, hu⟩ := ZMod.isUnit_two_iff.2 hq
  refine RelativeBarH1.hom_ext fun s ↦ LinearMap.ext fun m ↦ ?_
  obtain ⟨σ, hs⟩ := exists_ringAut_comp_eq ι s
  -- Compare `h` for two CM types differing only at the place of `ι`.
  have hS := Φ.cyclotomicPowerSum_sub_compl_singleton hζ hξ ⟨_, hΦ⟩ i
  rw [(hζ.embeddingExponent_eq_one_iff hξ _).2 hι, Units.val_one, one_pow, hi.neg_one_pow,
    sub_neg_eq_add, one_add_one_eq_two] at hS
  have hF := LinearMap.congr_fun (Φ.toAdd_halfTransfer_mkHom_sub_compl_singleton
    (hζ.ρ_restrictScalarsHom_eq_one hM) hc hcC hs (τ := ⟨_, hΦ⟩) rfl) ((↑u⁻¹ : ZMod q) • m)
  have hcm : (1 - M.ρ c) ((↑u⁻¹ : ZMod q) • m) = m := by
    rw [LinearMap.sub_apply, one_apply_eq_self, hζ.ρ_apply_of_isConj hM hc, hi.neg_one_pow,
      neg_one_smul, sub_neg_eq_add, ← two_smul (ZMod q), smul_smul, ← hu, Units.mul_inv, one_smul]
  rw [LinearMap.comp_apply, hcm, LinearMap.sub_apply] at hF
  refine .trans ?_ (congrArg f' hF)
  rw [map_sub, ← h Φ σ s hs, ← h _ σ s hs, ← map_sub, ← map_sub, ← sub_smul, hS, smul_smul, ← hu,
    Units.mul_inv, one_smul, LinearMap.comp_apply]

end Cyclotomic

end TauCeti.CMType
