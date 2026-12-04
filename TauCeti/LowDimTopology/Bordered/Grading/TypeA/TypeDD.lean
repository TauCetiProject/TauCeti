/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.TypeA.Basic
public import TauCeti.LowDimTopology.Bordered.TypeA.TypeDD
public import TauCeti.RingTheory.TensorProduct.Grading
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.GradedMonoid
import TauCeti.LinearAlgebra.Multilinear.Span

/-!
# Gradings of box tensor products of type `A` modules with type `DD` structures

Let `M` be a type `A` module over `A`, graded by `Mg` over a `G`-set `S` with differentials of
central degree `l_A` (`TauCeti.LowDimTopology.Bordered.Grading.TypeA.Basic`), and let `B` be a
second differential algebra, graded by `Bg` over a group `G_B` with differential of central degree
`l_B`. The box tensor product `M ⊠ N` with a type `DD` structure `N` over `A` and `B` is realized
through the `A∞` module `B ⊗ M` over `A ⊗ B` (`TauCeti.UngradedAInfinityRightModule.lTensor`) and
written in a basis as a type `D` structure over `B` (`TauCeti.TypeDStructure.typeABoxTypeD`), in
`TauCeti.LowDimTopology.Bordered.TypeA.TypeDD`. This file grades both.

* **The `A∞` module `B ⊗ M`.** A map `ρ : S → G_B → W` into a `G × G_B`-set, equivariant,
  `ρ (g • s) (h * k⁻¹) = (g, k) • ρ s h`, and with `ρ (l_A • s) (h * l_B) = ρ s h`, grades `B ⊗ M`:
  the pure tensor `b ⊗ m` has degree `ρ s h` for `b` of degree `h` and `m` of degree `s`
  (`TauCeti.lTensorGradedPart`). With these parts `B ⊗ M` is graded over the grading of `A ⊗ B`
  identifying `(l_A, 1)` with `(1, l_B)` (`TauCeti.tensorGradedPart`), with differentials of degree
  `(l_A, 1)` (`TauCeti.UngradedAInfinityRightModule.IsGraded.lTensor`). An input of degree `g` is a
  sum of pure tensors of degrees `(l_A ^ m, l_B ^ (-m)) g`, which move the output degree by a power
  of `(l_A, l_B⁻¹)`, and the term `d_B b ⊗ m` of `m₁` moves it by `(1, l_B)` instead of `(l_A, 1)`;
  the second hypothesis on `ρ` makes both invisible.
* **The type `D` structure `M ⊠ N`.** If `M` has a basis `(e_x)` adapted to the idempotents, with
  `e_x` of degree `gr_M x`, and the structure map of `N` has degree `(l_A, 1)` for a grading `gr_N`
  by a `G × G_B`-set `T`, then the structure map of `M ⊠ N` over `B` has degree `l_B` for the
  grading `e_x ⊗ y ↦ π (ρ (gr_M x) 1) (gr_N y)`. Here `W` also carries a left `G_B`-action with
  `ρ s (k * h) = k • ρ s h`, as `k • [s, h] = [s, k h]` on `(S × G_B)/⟨(l_A, l_B⁻¹)⟩`, and
  `π : W → T → V` into a `G_B`-set is balanced for `G × G_B` and `G_B`-equivariant in `W`, as the
  projection to the balanced product `W ×_{G × G_B} T`
  (`TauCeti.TypeDStructure.typeABoxTypeD_coeff_mem_homogeneousMatrices`). Taking the action on `V`
  from `T` instead would make it trivial on the commutators of `G_B`, among them `λ_B` for the
  bordered grading groups.

## Main results

* `TauCeti.UngradedAInfinityRightModule.IsGraded.lTensor`: the `A∞` module `B ⊗ M` over `A ⊗ B`
  is graded.
* `TauCeti.TypeDStructure.typeABoxTypeD_coeff_mem_homogeneousMatrices`: the box tensor product of
  a graded type `A` module with a graded type `DD` structure is a graded type `D` structure.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of modules with type `DD` bimodules) and §2.5 (gradings of bimodules by
  `G_1 ×_λ G_2`-sets).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {G : Type*} [Group G]
  {Ag : G → Submodule R A} {M : Type*} [AddCommGroup M] [Module R M] {S : Type*} [MulAction G S]
  {Mg : S → Submodule R M} {d : A →ₗ[R] A} {B : Type*} [Ring B] [Algebra R B] {GB : Type*}
  [Group GB] {Bg : GB → Submodule R B} {W : Type*} [MulAction (G × GB) W]

/-- A pair of central elements is central in `G × G_B`. -/
private theorem prodMk_mem_center {a : G} {b : GB} (ha : a ∈ Subgroup.center G)
    (hb : b ∈ Subgroup.center GB) : (a, b) ∈ Subgroup.center (G × GB) := by
  rw [Subgroup.center_prod]
  exact ⟨ha, hb⟩

/-- If `ρ` is equivariant and `ρ (l_A • s) (h * l_B) = ρ s h`, the powers of `(l_A, l_B⁻¹)` fix
the values of `ρ`. -/
private theorem smul_eq_of_mem_zpowers {lA : G} {lB : GB} {ρ : S → GB → W}
    (hρ : ∀ (g : G) (k : GB) s h, ρ (g • s) (h * k⁻¹) = (g, k) • ρ s h)
    (hρl : ∀ s h, ρ (lA • s) (h * lB) = ρ s h) {z : G × GB}
    (hz : z ∈ Subgroup.zpowers ((lA, lB⁻¹) : G × GB)) (s : S) (h : GB) : z • ρ s h = ρ s h := by
  have h₁ : ((lA, lB⁻¹) : G × GB) ∈ MulAction.stabilizer (G × GB) (ρ s h) := by
    rw [MulAction.mem_stabilizer_iff, ← hρ, inv_inv, hρl]
  exact (Subgroup.zpowers_le.mpr h₁) hz

/-- If `ρ` is equivariant and `ρ (l_A • s) (h * l_B) = ρ s h`, multiplying the second argument by
the central `l_B` on the left acts on the values of `ρ` as `(l_A⁻¹, 1)`. -/
private theorem apply_mul_left_eq_smul {lA : G} {lB : GB} {ρ : S → GB → W}
    (hρ : ∀ (g : G) (k : GB) s h, ρ (g • s) (h * k⁻¹) = (g, k) • ρ s h)
    (hρl : ∀ s h, ρ (lA • s) (h * lB) = ρ s h) (hlB : lB ∈ Subgroup.center GB) (s : S) (h : GB) :
    ρ s (lB * h) = ((lA⁻¹, 1) : G × GB) • ρ s h := by
  rw [← Subgroup.mem_center_iff.mp hlB h, ← hρ, inv_one, mul_one, ← hρl (lA⁻¹ • s) h,
    smul_inv_smul]

/-- **The `A∞` module `B ⊗ M` over `A ⊗ B` is graded.** Let `M` be graded by `Mg` over a `G`-set
`S`, with differentials of central degree `l_A`, and let `B` be graded multiplicatively by `Bg`,
with differential of central degree `l_B`. Let `ρ : S → G_B → W` map into a `G × G_B`-set,
equivariantly, `ρ (g • s) (h * k⁻¹) = (g, k) • ρ s h`, and with `ρ (l_A • s) (h * l_B) = ρ s h`.
Then `B ⊗ M` (`TauCeti.UngradedAInfinityRightModule.lTensor`) is graded by the parts
`TauCeti.lTensorGradedPart Bg Mg ρ`, the pure tensor `b ⊗ m` having degree `ρ s h` for `b` of
degree `h` and `m` of degree `s`, over the grading of `A ⊗ B` in which `(l_A, 1)` and `(1, l_B)`
are identified (`TauCeti.tensorGradedPart`), with differentials of degree `(l_A, 1)`. -/
theorem UngradedAInfinityRightModule.IsGraded.lTensor [CharP R 2]
    {Mm : UngradedAInfinityRightModule d M} {lA : G} (hMm : Mm.IsGraded Ag Mg lA)
    {dB : B →ₗ[R] B} (hB : IsUngradedDGAlgebra dB)
    (hBg : ∀ {g h : GB} {b b' : B}, b ∈ Bg g → b' ∈ Bg h → b * b' ∈ Bg (g * h)) {lB : GB}
    (hdB : ∀ {h : GB} {b : B}, b ∈ Bg h → dB b ∈ Bg (lB * h)) (hlA : lA ∈ Subgroup.center G)
    (hlB : lB ∈ Subgroup.center GB) {ρ : S → GB → W}
    (hρ : ∀ (g : G) (k : GB) s h, ρ (g • s) (h * k⁻¹) = (g, k) • ρ s h)
    (hρl : ∀ s h, ρ (lA • s) (h * lB) = ρ s h) :
    (Mm.lTensor hB).IsGraded (tensorGradedPart Ag Bg lA lB) (lTensorGradedPart Bg Mg ρ)
      ((lA, 1) : G × GB) := by
  refine UngradedAInfinityRightModule.isGraded_iff.mpr fun n g a w x ha hx ↦ ?_
  -- It suffices to treat a pure tensor `b₀ ⊗ m₀` spanning the part of degree `w`.
  refine Submodule.mem_comap.mp ((lTensorGradedPart_le_iff
    (p := Submodule.comap ((Mm.lTensor hB).act n a) _)).2 (fun s h hsh b₀ hb₀ m₀ hm₀ ↦ ?_) hx)
  subst hsh
  rw [Submodule.mem_comap]
  -- The parts of `A ⊗ B` are spanned by pure tensors of homogeneous elements; by multilinearity it
  -- suffices to treat inputs which are such pure tensors.
  let D (i : Fin n) : Set (A ⊗[R] B) := {y | ∃ (m : ℤ) (a' : A) (b' : B),
    a' ∈ Ag (lA ^ m * (g i).1) ∧ b' ∈ Bg (lB ^ (-m) * (g i).2) ∧ a' ⊗ₜ[R] b' = y}
  have hspan (i : Fin n) : a i ∈ Submodule.span R (D i) :=
    (tensorGradedPart_le_iff (p := Submodule.span R (D i))).2
      (fun m a' ha' b' hb' ↦ Submodule.subset_span ⟨m, a', b', ha', hb', rfl⟩) (ha i)
  refine Submodule.span_le.mpr ?_ (((LinearMap.applyₗ (b₀ ⊗ₜ[R] m₀)).compMultilinearMap
    ((Mm.lTensor hB).act n)).map_mem_span_image_pi D hspan)
  rintro _ ⟨y, hy, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies, D, Set.mem_ofPred_eq] at hy
  choose e a' b' ha' hb' hy using hy
  obtain rfl : y = fun i ↦ a' i ⊗ₜ[R] b' i := funext fun i ↦ (hy i).symm
  rw [SetLike.mem_coe, LinearMap.compMultilinearMap_apply, LinearMap.applyₗ_apply_apply,
    lTensor_act_tmul_tmul]
  refine add_mem ?_ ?_
  · -- The degrees of the factors multiply to the allowed degree up to the power
    -- `z = (l_A, l_B⁻¹) ^ (e₁ + ⋯ + eₙ)`, which is central and fixes the values of `ρ`.
    have hc := prodMk_mem_center hlA ((Subgroup.center GB).inv_mem hlB)
    set z := ((lA, lB⁻¹) : G × GB) ^ (∑ i, e i)
    have hzc := Subgroup.mem_center_iff.mp ((Subgroup.center _).inv_mem
      ((Subgroup.center _).zpow_mem hc (∑ i, e i)))
    convert tmul_mem_lTensorGradedPart (ρ := ρ)
      (SetLike.mul_list_prod_ofFn_mem_of_mul_mem Bg hBg hb' hb₀) (hMm.act_mem ha' hm₀) using 2
    set Pa := (List.ofFn fun i ↦ lA ^ e i * (g i).1).prod
    set Pb := (List.ofFn fun i ↦ lB ^ (-e i) * (g i).2).prod
    have hprod : ((Pa, Pb) : G × GB) = z * (List.ofFn g).prod := by
      rw [← List.prod_ofFn_zpow_mul (fun i ↦ Subgroup.mem_center_iff.mp hc (g i))]
      ext <;> simp [Pa, Pb, Prod.fst_list_prod, Prod.snd_list_prod, List.map_ofFn,
        Function.comp_def, inv_zpow']
    have key : ((Pa⁻¹ * lA ^ ((n : ℤ) - 1), Pb⁻¹) : G × GB) =
        (List.ofFn g).prod⁻¹ * ((lA, 1) : G × GB) ^ ((n : ℤ) - 1) * z⁻¹ := by
      calc _ = ((Pa, Pb) : G × GB)⁻¹ * ((lA, 1) : G × GB) ^ ((n : ℤ) - 1) := by
            ext <;> simp [Prod.pow_mk]
        _ = _ := by rw [hprod, mul_inv_rev, mul_assoc, mul_assoc, hzc]
    rw [smul_smul, smul_smul, ← inv_inv Pb, hρ, key, mul_smul _ z⁻¹,
      smul_eq_of_mem_zpowers hρ hρl (inv_mem (Subgroup.zpow_mem_zpowers _ _))]
  · split_ifs with hn
    · subst hn
      -- `m₁(b₀ ⊗ m₀)` also has the term `d_B b₀ ⊗ m₀`, of degree `ρ s (l_B h)`.
      convert tmul_mem_lTensorGradedPart (ρ := ρ) (hdB hb₀) hm₀ using 2
      rw [apply_mul_left_eq_smul hρ hρl hlB]
      simp
    · exact zero_mem _

namespace TypeDStructure

variable [CharP R 2] {dB : B →ₗ[R] B} {K K' : Type*} [DecidableEq K] {ιA : K → A} {ιB : K' → B}
  {Y : Type*} [Fintype Y] [DecidableEq Y] {N : TypeDDStructure d dB ιA ιB Y} {X : Type*}
  [Fintype X] [DecidableEq X] {σ : X → K} {bM : Module.Basis X R M}
  {Mm : UngradedAInfinityRightModule d M}
  (hB : IsUngradedDGAlgebra dB) (hMu : Mm.IsStrictlyUnital ιA)
  (hbd : N.IsBounded ∨ ∃ K, ∀ n, K ≤ n → Mm.act n = 0) (hιA : ∀ s, d (ιA s) = 0)
  (hidemB : ∀ t, IsIdempotentElem (ιB t)) (hιB : ∀ t, dB (ιB t) = 0)
  (hbM : ∀ x s, Mm.act 1 (fun _ => ιA s) (bM x) = if σ x = s then bM x else 0)

/-- **The box tensor product `M ⊠ N` of a graded type `A` module with a graded type `DD` structure
is a graded type `D` structure.** Let `M` have a basis `(e_x)` adapted to the idempotents, with
`e_x` of degree `gr_M x` in a `G`-set `S`, and let `M` be graded by the spans of these basis
vectors, with differentials of central degree `l_A`. Let `B` be graded multiplicatively by `Bg`,
with differential of central degree `l_B` and idempotents of degree `1`, and let the structure map
of the type `DD` structure `N` over `A` and `B` have degree `(l_A, 1)` for a grading `gr_N` of its
generators by a `G × G_B`-set `T`, over the grading of `A ⊗ B` identifying `(l_A, 1)` with
`(1, l_B)`. Let `ρ : S → G_B → W` be as in
`TauCeti.UngradedAInfinityRightModule.IsGraded.lTensor`, and equivariant for a left `G_B`-action on
`W`, `ρ s (k * h) = k • ρ s h`. Let `π : W → T → V` into a `G_B`-set be balanced,
`π (k • w) t = π w (k⁻¹ • t)`, and `G_B`-equivariant in `W`, `π (k • w) t = k • π w t`. Then the
structure map of `M ⊠ N` (`TauCeti.TypeDStructure.typeABoxTypeD`) has degree `l_B` for the grading
`e_x ⊗ y ↦ π (ρ (gr_M x) 1) (gr_N y)` of its generators. -/
theorem typeABoxTypeD_coeff_mem_homogeneousMatrices {grM : X → S} {lA : G}
    (hMm : Mm.IsGraded Ag (fun s ↦ Submodule.span R (bM '' (grM ⁻¹' {s}))) lA)
    (hBg : ∀ {g h : GB} {b b' : B}, b ∈ Bg g → b' ∈ Bg h → b * b' ∈ Bg (g * h)) {lB : GB}
    (hdB : ∀ {h : GB} {b : B}, b ∈ Bg h → dB b ∈ Bg (lB * h)) (hlA : lA ∈ Subgroup.center G)
    (hlB : lB ∈ Subgroup.center GB) (hιBg : ∀ t, ιB t ∈ Bg 1) {ρ : S → GB → W}
    (hρ : ∀ (g : G) (k : GB) s h, ρ (g • s) (h * k⁻¹) = (g, k) • ρ s h)
    (hρl : ∀ s h, ρ (lA • s) (h * lB) = ρ s h) [MulAction GB W]
    (hρB : ∀ (k : GB) s h, ρ s (k * h) = k • ρ s h) {T : Type*} [MulAction (G × GB) T]
    {grN : Y → T}
    (hN : N.coeff ∈ homogeneousMatrices (tensorGradedPart Ag Bg lA lB) grN grN
      ((lA, 1) : G × GB))
    {V : Type*} [MulAction GB V] {π : W → T → V}
    (hπ : ∀ (k : G × GB) w t, π (k • w) t = π w (k⁻¹ • t))
    (hπB : ∀ (k : GB) w t, π (k • w) t = k • π w t) :
    (N.typeABoxTypeD hB hMu hbd hιA hidemB hιB hbM).coeff ∈ homogeneousMatrices Bg
      (fun p ↦ π (ρ (grM p.val.1) 1) (grN p.val.2))
      (fun p ↦ π (ρ (grM p.val.1) 1) (grN p.val.2)) lB := by
  set Mg : S → Submodule R M := fun s ↦ Submodule.span R (bM '' (grM ⁻¹' {s}))
  have hcen := prodMk_mem_center hlA (one_mem (Subgroup.center GB))
  refine mem_homogeneousMatrices_iff.mpr fun p q ↦ ?_
  rw [typeABoxTypeD_coeff]
  -- The generator `ιB t ⊗ e_x ⊗ y` has degree `⟦ρ (gr_M x) 1, gr_N y⟧`.
  have hφ : Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1) ∈
      boxGradedPart (lTensorGradedPart Bg Mg ρ) grN
        (BalancedProduct.mk (G × GB) (ρ (grM p.val.1) 1) (grN p.val.2)) := by
    refine mem_boxGradedPart_iff.2 fun y ↦ ?_
    by_cases hy : y = p.val.2
    · subst hy
      rw [Pi.single_eq_same]
      exact Submodule.mem_iSup_of_mem ⟨ρ (grM p.val.1) 1, rfl⟩
        (tmul_mem_lTensorGradedPart (hιBg _) (Submodule.subset_span ⟨p.val.1, rfl, rfl⟩))
    · rw [Pi.single_eq_of_ne hy]
      exact zero_mem _
  have hD := typeABoxDifferential_mem_boxGradedPart (l := ⟨_, hcen⟩)
    (hMm.lTensor (Bg := Bg) hB hBg hdB hlA hlB hρ hρl) hN hφ
  rw [mem_boxGradedPart_iff] at hD
  replace hD := hD q.val.2
  -- The coordinate at `e_x'` of an element of degree `w` is a sum of elements of the degrees `h`
  -- with `ρ (gr_M x') h = w` (`TauCeti.basis_repr_mem_of_mem_lTensorGradedPart`).
  refine Submodule.iSup_induction _ (motive := fun y ↦
    (Algebra.TensorProduct.basis B bM).repr y q.val.1 ∈ _) hD ?_ (by simp)
    fun x y hx hy ↦ by simpa using add_mem hx hy
  rintro ⟨w, hw⟩ y hy
  refine (iSup_le fun hh ↦ ?_ : (⨆ hh : {h : GB // ρ (grM q.val.1) h = w}, Bg hh.val) ≤ _)
    (basis_repr_mem_of_mem_lTensorGradedPart hy q.val.1)
  obtain ⟨h, hsh⟩ := hh
  refine le_iSup_of_le ⟨h, ?_⟩ le_rfl
  -- `π` turns the balanced product into the grading of the generators.
  rw [BalancedProduct.center_smul_mk, BalancedProduct.mk_eq_mk_iff] at hw
  obtain ⟨k, hk, hkt⟩ := hw
  calc h • π (ρ (grM q.val.1) 1) (grN q.val.2)
      = π (ρ (grM q.val.1) h) (grN q.val.2) := by
        rw [← hπB, ← hρB, mul_one]
    _ = π (ρ (grM p.val.1) 1) (((lA, 1) : G × GB) • grN p.val.2) := by
        rw [hsh, ← hk, ← hkt, hπ, inv_smul_smul]
    _ = lB • π (ρ (grM p.val.1) 1) (grN p.val.2) := by
        rw [← inv_inv ((lA, 1) : G × GB), ← hπ, Prod.inv_mk, inv_one,
          ← apply_mul_left_eq_smul hρ hρl hlB, hρB, hπB]

end TypeDStructure

end TauCeti
