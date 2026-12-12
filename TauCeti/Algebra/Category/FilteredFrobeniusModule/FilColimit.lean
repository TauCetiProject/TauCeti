/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic
public import TauCeti.LinearAlgebra.DFinsupp
public import TauCeti.RingTheory.Length

/-!
# The total divided Frobenius map of a filtered Frobenius module

Let `M` be a filtered Frobenius module over `(W, σ, ϖ)`, with filtration `Fil^i M` and divided
Frobenius maps `φ^i : Fil^i M → M` satisfying `φ^i x = ϖ • φ^(i + 1) x` on `Fil^(i + 1) M`.
Fontaine and Laffaille package all the `φ^i` into a single map: let `M~` (their M-tilde) be the
colimit of the diagram formed by the steps `Fil^i M`, the inclusions `Fil^(i + 1) M → Fil^i M`
and the multiplications by `ϖ` on `Fil^(i + 1) M`. Concretely `M~` is the quotient of
`⊕ᵢ Fil^i M` by the relations identifying the copy of `x ∈ Fil^(i + 1) M` in degree `i` with the
copy of `ϖ • x` in degree `i + 1` (`TauCeti.FilteredFrobeniusModule.FilColimit`). When `σ`
fixes `ϖ`, as the Witt vector Frobenius fixes `p`, the maps `φ^i` are compatible with these
relations, so they induce one `σ`-semilinear map `φ_M : M~ → M`
(`TauCeti.FilteredFrobeniusModule.totalPhi`). When `σ` is surjective, the image of `φ_M` is the
submodule spanned by the images of the `φ^i`, so `M` is generating exactly when `φ_M` is
surjective.

If the filtration of `M` has support `[a, b]`, then `M~` has the same length as `M`. Indeed the
images `M~_j` of `⊕_{i ≥ j} Fil^i M` form a filtration of `M~` with `M~_a = M~` and `M~_(b+1) = 0`,
and its graded pieces are those of the filtration of `M`: the map `M~ → M ⧸ Fil^(j+1) M` sending
the copy of `x ∈ Fil^i M` to `ϖ ^ (j - i) • x` for `i ≤ j`, and to `0` for `i > j`, is well
defined, and on `M~_j` its image is `Fil^j M ⧸ Fil^(j+1) M` and its kernel is `M~_(j+1)`. Since
`φ_M` is semilinear for a surjective `σ`, it follows that for an object of finite length,
generation, surjectivity, injectivity and bijectivity of `φ_M` are all equivalent
(Fontaine–Laffaille, Proposition 1.6). This is the input from which Fontaine and Laffaille deduce
that their torsion category `MF_tor` is abelian, with strict morphisms.

## Main definitions

* `TauCeti.FilteredFrobeniusModule.FilColimit M`: the module `M~`, the quotient of
  `Π₀ i, Fil^i M` by `TauCeti.FilteredFrobeniusModule.filColimitRelations M`.
* `TauCeti.FilteredFrobeniusModule.filColimitMk M i`: the map `Fil^i M → M~` from degree `i`.
* `TauCeti.FilteredFrobeniusModule.filColimitLift g hg`: the semilinear map out of `M~` induced by
  semilinear maps `g i` out of the steps `Fil^i M` compatible with the relations.
* `TauCeti.FilteredFrobeniusModule.totalPhi M`: the total divided Frobenius map `φ_M : M~ → M`.
* `TauCeti.FilteredFrobeniusModule.filColimitMapOfLE g hg`: the map `M~ → Ñ` induced by a linear
  map `g` preserving the filtrations.
* `TauCeti.FilteredFrobeniusModule.filColimitMap f`: the map `M~ → Ñ` induced by a morphism
  `f : M ⟶ N`.

## Main results

* `TauCeti.FilteredFrobeniusModule.filColimitMk_succ`: the copy of `x ∈ Fil^(i + 1) M` in
  degree `i` is the copy of `ϖ • x` in degree `i + 1`.
* `TauCeti.FilteredFrobeniusModule.filColimit_hom_ext`: semilinear maps out of `M~` are determined
  by their compositions with the maps `filColimitMk M i`.
* `TauCeti.FilteredFrobeniusModule.filColimitLift_filColimitMk`: `filColimitLift g hg` restricts
  to `g i` in degree `i`.
* `TauCeti.FilteredFrobeniusModule.totalPhi_filColimitMk`: `φ_M` restricts to `φ^i` in degree
  `i`.
* `TauCeti.FilteredFrobeniusModule.totalPhi_filColimitMap`: `φ_M` is natural in `M`.
* `TauCeti.FilteredFrobeniusModule.range_totalPhi`,
  `TauCeti.FilteredFrobeniusModule.isGenerating_iff_surjective_totalPhi`: for surjective `σ`, the
  image of `φ_M` is the span of the images of the `φ^i`, and `M` is generating iff `φ_M` is
  surjective.
* `TauCeti.FilteredFrobeniusModule.length_filColimit`: if the filtration of `M` has support
  `[a, b]`, then `M~` and `M` have the same length.
* `TauCeti.FilteredFrobeniusModule.isGenerating_iff_injective_totalPhi`,
  `TauCeti.FilteredFrobeniusModule.isGenerating_iff_bijective_totalPhi`: for surjective `σ` and `M`
  of finite length, `M` is generating iff `φ_M` is injective, iff it is bijective.

## References

* J.-M. Fontaine and G. Laffaille, *Construction de représentations p-adiques*, Ann. Sci. École
  Norm. Sup. (4) 15 (1982), §1.4 (the module `M~` and the map `φ_M`), Proposition 1.6 and
  Lemma 1.7.
-/

public section

open CategoryTheory

universe v u

namespace TauCeti

namespace FilteredFrobeniusModule

variable {W : Type u} [CommRing W] {σ : W →+* W} {ϖ : W}

section FilColimit

variable (M : FilteredFrobeniusModule.{v} σ ϖ)

/-- The relations defining `M~`: for `x ∈ Fil^(i + 1) M`, the copy of `x` in degree `i` minus the
copy of `ϖ • x` in degree `i + 1`. -/
def filColimitRelations : Submodule W (Π₀ i : ℤ, M.fil i) :=
  Submodule.span W (⋃ i : ℤ, Set.range fun x : M.fil (i + 1) =>
    DFinsupp.single i ⟨x, M.fil_antitone (lt_add_one i).le x.property⟩ -
      DFinsupp.single (i + 1) (ϖ • x))

/-- Fontaine and Laffaille's module `M~`: the colimit of the diagram formed by the steps
`Fil^i M`, the inclusions `Fil^(i + 1) M → Fil^i M` and the multiplications by `ϖ` on
`Fil^(i + 1) M`, realised as a quotient of `Π₀ i, Fil^i M`. -/
abbrev FilColimit : Type v :=
  (Π₀ i : ℤ, M.fil i) ⧸ M.filColimitRelations

/-- The map `Fil^i M → M~` from degree `i`. -/
def filColimitMk (i : ℤ) : M.fil i →ₗ[W] M.FilColimit :=
  M.filColimitRelations.mkQ ∘ₗ DFinsupp.lsingle (R := W) (M := fun i : ℤ => M.fil i) i

theorem filColimitMk_def (i : ℤ) :
    M.filColimitMk i =
      M.filColimitRelations.mkQ ∘ₗ DFinsupp.lsingle (R := W) (M := fun i : ℤ => M.fil i) i :=
  (rfl)

theorem filColimitMk_apply (i : ℤ) (x : M.fil i) :
    M.filColimitMk i x = Submodule.Quotient.mk (DFinsupp.single i x) := (rfl)

variable {M}

/-- The copy of `x ∈ Fil^(i + 1) M` in degree `i` is the copy of `ϖ • x` in degree `i + 1`. -/
theorem filColimitMk_succ {i : ℤ} {x : M} (hx : x ∈ M.fil i) (hx' : x ∈ M.fil (i + 1)) :
    M.filColimitMk i ⟨x, hx⟩ = M.filColimitMk (i + 1) ⟨ϖ • x, Submodule.smul_mem _ _ hx'⟩ := by
  rw [filColimitMk_apply, filColimitMk_apply, Submodule.Quotient.eq]
  exact Submodule.subset_span (Set.mem_iUnion.2 ⟨i, ⟨x, hx'⟩, rfl⟩)

/-- The copies of the same element in two equal degrees agree. -/
theorem filColimitMk_congr {i j : ℤ} (h : i = j) {x y : M} (hxy : x = y) (hx : x ∈ M.fil i)
    (hy : y ∈ M.fil j) : M.filColimitMk i ⟨x, hx⟩ = M.filColimitMk j ⟨y, hy⟩ := by
  subst h hxy
  rfl

/-- The copy of `x ∈ Fil^(i + n) M` in degree `i` is the copy of `ϖ ^ n • x` in degree
`i + n`. -/
theorem filColimitMk_eq_pow_smul (i : ℤ) (n : ℕ) {x : M} (hx : x ∈ M.fil i)
    (hx' : x ∈ M.fil (i + n)) :
    M.filColimitMk i ⟨x, hx⟩ = M.filColimitMk (i + n) ⟨ϖ ^ n • x, Submodule.smul_mem _ _ hx'⟩ := by
  induction n generalizing x with
  | zero => exact filColimitMk_congr (by simp) (by simp) _ _
  | succ n ih =>
    have hx'' : x ∈ M.fil (i + n + 1) := by rwa [Nat.cast_succ, ← add_assoc] at hx'
    rw [ih hx (M.fil_antitone (by omega) hx'),
      filColimitMk_succ _ (Submodule.smul_mem _ _ hx'')]
    exact filColimitMk_congr (by push_cast; ring) (by rw [pow_succ', mul_smul]) _ _

/-- The degree-`i` copies of the steps `Fil^i M` span `M~`. -/
theorem iSup_range_filColimitMk : ⨆ i, LinearMap.range (M.filColimitMk i) = ⊤ := by
  simp only [filColimitMk_def, LinearMap.range_comp, ← Submodule.map_iSup,
    DFinsupp.iSup_range_lsingle, Submodule.map_top, Submodule.range_mkQ]

/-- **Semilinear maps out of `M~` are determined on each degree.** -/
@[ext (high + 1)] -- Above `Submodule.linearMap_qext`, so `ext` reduces to the degrees `Fil^i M`
theorem filColimit_hom_ext {R : Type*} [Ring R] {τ : W →+* R} {P : Type*} [AddCommGroup P]
    [Module R P] ⦃f g : M.FilColimit →ₛₗ[τ] P⦄
    (h : ∀ i, f ∘ₛₗ M.filColimitMk i = g ∘ₛₗ M.filColimitMk i) : f = g := by
  apply Submodule.linearMap_qext
  apply LinearMap.toAddMonoidHom_injective
  refine DFinsupp.addHom_ext fun i x => ?_
  exact LinearMap.congr_fun (h i) x

section Lift

variable {R : Type*} [Ring R] {τ : W →+* R} {P : Type*} [AddCommGroup P] [Module R P]

/-- **The universal property of `M~`.** The `τ`-semilinear map `M~ → P` induced by `τ`-semilinear
maps `g i : Fil^i M → P` compatible with the relations of `M~`: `g i x = g (i + 1) (ϖ • x)` for
`x ∈ Fil^(i + 1) M`. -/
def filColimitLift (g : ∀ i, M.fil i →ₛₗ[τ] P)
    (hg : ∀ i (x : M) (hx : x ∈ M.fil (i + 1)),
      g i ⟨x, M.fil_antitone (lt_add_one i).le hx⟩ =
        g (i + 1) ⟨ϖ • x, Submodule.smul_mem _ _ hx⟩) :
    M.FilColimit →ₛₗ[τ] P :=
  M.filColimitRelations.liftQ (DFinsupp.lsumₛₗ ℕ g) <| by
    rw [filColimitRelations, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, hx⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, DFinsupp.lsumₛₗ_single,
      DFinsupp.lsumₛₗ_single, SetLike.mk_smul_mk, hg i x hx, sub_self]

/-- On the copy of `Fil^i M` in degree `i`, the map `filColimitLift g hg` is `g i`. -/
@[simp]
theorem filColimitLift_filColimitMk (g : ∀ i, M.fil i →ₛₗ[τ] P)
    (hg : ∀ i (x : M) (hx : x ∈ M.fil (i + 1)),
      g i ⟨x, M.fil_antitone (lt_add_one i).le hx⟩ =
        g (i + 1) ⟨ϖ • x, Submodule.smul_mem _ _ hx⟩) (i : ℤ) (x : M.fil i) :
    M.filColimitLift g hg (M.filColimitMk i x) = g i x := by
  rw [filColimitMk_apply, filColimitLift, Submodule.liftQ_apply, DFinsupp.lsumₛₗ_single]

@[simp]
theorem filColimitLift_comp_filColimitMk (g : ∀ i, M.fil i →ₛₗ[τ] P)
    (hg : ∀ i (x : M) (hx : x ∈ M.fil (i + 1)),
      g i ⟨x, M.fil_antitone (lt_add_one i).le hx⟩ =
        g (i + 1) ⟨ϖ • x, Submodule.smul_mem _ _ hx⟩) (i : ℤ) :
    M.filColimitLift g hg ∘ₛₗ M.filColimitMk i = g i :=
  LinearMap.ext (filColimitLift_filColimitMk g hg i)

end Lift

end FilColimit

/-! ### The total divided Frobenius map -/

section TotalPhi

variable (M : FilteredFrobeniusModule.{v} σ ϖ)

/-- **The total divided Frobenius map** `φ_M : M~ → M`, the `σ`-semilinear map restricting to
`φ^i` on the copy of `Fil^i M` in degree `i`. It is well defined because `φ^i x = ϖ • φ^(i + 1) x`
on `Fil^(i + 1) M`, provided `σ` fixes `ϖ`, as the Witt vector Frobenius fixes `p`. -/
def totalPhi (hϖ : σ ϖ = ϖ) : M.FilColimit →ₛₗ[σ] M :=
  M.filColimitLift M.phi fun i x hx => by
    rw [M.phi_succ i x hx, ← SetLike.mk_smul_mk, (M.phi (i + 1)).map_smulₛₗ, hϖ]

variable {M}

/-- On the copy of `Fil^i M` in degree `i`, the total divided Frobenius map is `φ^i`. -/
@[simp]
theorem totalPhi_filColimitMk (hϖ : σ ϖ = ϖ) (i : ℤ) (x : M.fil i) :
    M.totalPhi hϖ (M.filColimitMk i x) = M.phi i x :=
  filColimitLift_filColimitMk _ _ i x

@[simp]
theorem totalPhi_comp_filColimitMk (hϖ : σ ϖ = ϖ) (i : ℤ) :
    M.totalPhi hϖ ∘ₛₗ M.filColimitMk i = M.phi i :=
  LinearMap.ext (totalPhi_filColimitMk hϖ i)

/-- The image of the total divided Frobenius map is the sum of the images of the `φ^i`. -/
theorem range_totalPhi [RingHomSurjective σ] (hϖ : σ ϖ = ϖ) :
    LinearMap.range (M.totalPhi hϖ) = ⨆ i, LinearMap.range (M.phi i) := by
  rw [LinearMap.range_eq_map, ← iSup_range_filColimitMk, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  rw [← LinearMap.range_comp, totalPhi_comp_filColimitMk]

/-- If `σ` is surjective, `M` is generating iff its total divided Frobenius map is
surjective. -/
theorem isGenerating_iff_surjective_totalPhi [RingHomSurjective σ] (hϖ : σ ϖ = ϖ) :
    M.IsGenerating ↔ Function.Surjective (M.totalPhi hϖ) := by
  rw [isGenerating_iff_iSup_range, ← range_totalPhi hϖ, LinearMap.range_eq_top]

end TotalPhi

/-! ### Functoriality -/

section Map

variable {M N P : FilteredFrobeniusModule.{v} σ ϖ}

/-- The map `M~ → Ñ` induced by a linear map `g : M → N` carrying each `Fil^i M` into `Fil^i N`,
applying `g` in each degree. The module `M~` only depends on the filtration of `M`, so `g` need
not commute with the divided Frobenius maps. -/
def filColimitMapOfLE (g : M →ₗ[W] N) (hg : ∀ i, M.fil i ≤ (N.fil i).comap g) :
    M.FilColimit →ₗ[W] N.FilColimit :=
  M.filColimitLift (fun i => N.filColimitMk i ∘ₗ g.restrict fun _ hx => hg i hx)
    fun i x hx => by
      simp only [LinearMap.comp_apply, LinearMap.restrict_apply]
      rw [filColimitMk_succ _ (hg _ hx)]
      exact filColimitMk_congr rfl (map_smul g ϖ x).symm _ _

@[simp]
theorem filColimitMapOfLE_filColimitMk (g : M →ₗ[W] N) (hg : ∀ i, M.fil i ≤ (N.fil i).comap g)
    (i : ℤ) (x : M.fil i) :
    filColimitMapOfLE g hg (M.filColimitMk i x) = N.filColimitMk i ⟨g x, hg i x.property⟩ := by
  rw [filColimitMapOfLE, filColimitLift_filColimitMk, LinearMap.comp_apply,
    LinearMap.restrict_apply]

theorem filColimitMapOfLE_comp (g₁ : M →ₗ[W] N) (hg₁ : ∀ i, M.fil i ≤ (N.fil i).comap g₁)
    (g₂ : N →ₗ[W] P) (hg₂ : ∀ i, N.fil i ≤ (P.fil i).comap g₂) :
    filColimitMapOfLE (g₂ ∘ₗ g₁) (fun i _ hx => hg₂ i (hg₁ i hx)) =
      filColimitMapOfLE g₂ hg₂ ∘ₗ filColimitMapOfLE g₁ hg₁ := by
  ext
  simp

/-- The map `M~ → Ñ` induced by a morphism `f : M ⟶ N`, applying `f` in each degree. -/
def filColimitMap (f : M ⟶ N) : M.FilColimit →ₗ[W] N.FilColimit :=
  filColimitMapOfLE f.hom f.map_fil

@[simp]
theorem filColimitMap_filColimitMk (f : M ⟶ N) (i : ℤ) (x : M.fil i) :
    filColimitMap f (M.filColimitMk i x) = N.filColimitMk i ⟨f.hom x, f.map_fil i x.property⟩ :=
  filColimitMapOfLE_filColimitMk _ _ i x

@[simp]
theorem filColimitMap_id : filColimitMap (𝟙 M) = LinearMap.id := by
  ext
  simp

theorem filColimitMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    filColimitMap (f ≫ g) = filColimitMap g ∘ₗ filColimitMap f := by
  ext
  simp

/-- **Naturality of the total divided Frobenius map**: `φ_N ∘ f~ = f ∘ φ_M`. -/
theorem totalPhi_filColimitMap (hϖ : σ ϖ = ϖ) (f : M ⟶ N) (z : M.FilColimit) :
    N.totalPhi hϖ (filColimitMap f z) = f.hom (M.totalPhi hϖ z) := by
  have : N.totalPhi hϖ ∘ₛₗ filColimitMap f = f.hom ∘ₛₗ M.totalPhi hϖ := by
    ext
    simp [f.hom_phi]
  exact LinearMap.congr_fun this z

end Map

/-! ### The length of `M~` -/

section Length

variable {M : FilteredFrobeniusModule.{v} σ ϖ}

/-- The image `M~_j` of `⊕_{i ≥ j} Fil^i M` in `M~`. -/
private def colimFil (j : ℤ) : Submodule W M.FilColimit :=
  ⨆ (i : ℤ) (_ : j ≤ i), LinearMap.range (M.filColimitMk i)

private theorem filColimitMk_mem_colimFil {j i : ℤ} (h : j ≤ i) (x : M.fil i) :
    M.filColimitMk i x ∈ colimFil j :=
  Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem h (LinearMap.mem_range_self _ x))

private theorem range_filColimitMk_le_colimFil {j i : ℤ} (h : j ≤ i) :
    LinearMap.range (M.filColimitMk i) ≤ colimFil j := by
  rintro _ ⟨x, rfl⟩
  exact filColimitMk_mem_colimFil h x

private theorem colimFil_le {j : ℤ} {N : Submodule W M.FilColimit}
    (h : ∀ i, j ≤ i → LinearMap.range (M.filColimitMk i) ≤ N) : colimFil j ≤ N :=
  iSup₂_le h

private theorem colimFil_eq_sup (j : ℤ) :
    colimFil (M := M) j = LinearMap.range (M.filColimitMk j) ⊔ colimFil (j + 1) := by
  refine le_antisymm (colimFil_le fun i hi => ?_)
    (sup_le (range_filColimitMk_le_colimFil le_rfl) (colimFil_le fun i hi => ?_))
  · rcases hi.eq_or_lt with rfl | hi
    · exact le_sup_left
    · exact le_sup_of_le_right (range_filColimitMk_le_colimFil (by omega))
  · exact range_filColimitMk_le_colimFil (by omega)

private theorem colimFil_succ_le (j : ℤ) : colimFil (M := M) (j + 1) ≤ colimFil j :=
  le_sup_right.trans (colimFil_eq_sup j).ge

private theorem colimFil_eq_bot {b j : ℤ} (hb : M.fil (b + 1) = ⊥) (hj : b < j) :
    colimFil (M := M) j = ⊥ := by
  refine le_bot_iff.1 (colimFil_le fun i hi => ?_)
  rintro _ ⟨x, rfl⟩
  have hx0 : x = 0 := Subtype.ext <| by
    have := M.fil_antitone (show b + 1 ≤ i by omega) x.property
    rwa [hb, Submodule.mem_bot] at this
  rw [hx0, map_zero]
  exact zero_mem _

private theorem colimFil_eq_top {a : ℤ} (ha : M.fil a = ⊤) : colimFil (M := M) a = ⊤ := by
  refine top_le_iff.1 (iSup_range_filColimitMk (M := M) ▸ iSup_le fun i => ?_)
  rcases le_or_gt a i with hai | hia
  · exact le_iSup₂_of_le i hai le_rfl
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    have hxa : x ∈ M.fil (i + (a - i).toNat) := by
      rw [show i + ((a - i).toNat : ℤ) = a by omega, ha]
      exact Submodule.mem_top
    rw [filColimitMk_eq_pow_smul i _ hx hxa]
    exact filColimitMk_mem_colimFil (by omega) _

/-- The degree-`i` component of the map `M~ → M ⧸ Fil^(j + 1) M` sending the copy of `x` in degree
`i` to `ϖ ^ (j - i) • x` for `i ≤ j` and to `0` for `i > j`. -/
private def evalComponent (j i : ℤ) : M.fil i →ₗ[W] M ⧸ M.fil (j + 1) :=
  if i ≤ j then ϖ ^ (j - i).toNat • ((M.fil (j + 1)).mkQ ∘ₗ (M.fil i).subtype) else 0

private theorem evalComponent_of_le {j i : ℤ} (h : i ≤ j) (x : M.fil i) :
    evalComponent j i x = ϖ ^ (j - i).toNat • Submodule.Quotient.mk (x : M) := by
  simp [evalComponent, h]

private theorem evalComponent_of_lt {j i : ℤ} (h : j < i) (x : M.fil i) :
    evalComponent j i x = 0 := by
  simp [evalComponent, not_le.2 h]

/-- The map `M~ → M ⧸ Fil^(j + 1) M` with components `evalComponent j i`; its restriction to
`M~_j` has image `Fil^j M ⧸ Fil^(j + 1) M` and kernel `M~_(j+1)`. -/
private def colimEval (j : ℤ) : M.FilColimit →ₗ[W] M ⧸ M.fil (j + 1) :=
  M.filColimitLift (evalComponent j) fun i x hx => by
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [evalComponent_of_le hij.le, evalComponent_of_le (show i + 1 ≤ j by omega),
        show (j - i).toNat = (j - (i + 1)).toNat + 1 by omega, pow_succ, mul_smul,
        Submodule.Quotient.mk_smul]
    · rw [evalComponent_of_le le_rfl, evalComponent_of_lt (lt_add_one i), sub_self,
        Int.toNat_zero, pow_zero, one_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2 hx
    · rw [evalComponent_of_lt hij, evalComponent_of_lt (by omega)]

private theorem colimEval_filColimitMk (j i : ℤ) (x : M.fil i) :
    colimEval j (M.filColimitMk i x) = evalComponent j i x :=
  filColimitLift_filColimitMk _ _ i x

private theorem colimFil_succ_le_ker (j : ℤ) :
    colimFil (M := M) (j + 1) ≤ LinearMap.ker (colimEval j) :=
  colimFil_le fun i hi => by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, colimEval_filColimitMk, evalComponent_of_lt (by omega)]

/-- An element of `M~_j` is the copy of some `x ∈ Fil^j M` in degree `j` plus an element of
`M~_(j+1)`. -/
private theorem exists_eq_filColimitMk_add {j : ℤ} {z : M.FilColimit} (hz : z ∈ colimFil j) :
    ∃ x : M.fil j, ∃ w ∈ colimFil (M := M) (j + 1), M.filColimitMk j x + w = z := by
  rw [colimFil_eq_sup, Submodule.mem_sup] at hz
  obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := hz
  exact ⟨x, w, hw, rfl⟩

private theorem colimEval_of_eq_add {j : ℤ} {x : M.fil j} {w : M.FilColimit}
    (hw : w ∈ colimFil (j + 1)) :
    colimEval j (M.filColimitMk j x + w) = Submodule.Quotient.mk (x : M) := by
  rw [map_add, colimFil_succ_le_ker j hw, add_zero, colimEval_filColimitMk,
    evalComponent_of_le le_rfl, sub_self, Int.toNat_zero, pow_zero, one_smul]

/-- The quotient map `Fil^j M → M ⧸ Fil^(j + 1) M`, whose image is the graded piece
`Fil^j M ⧸ Fil^(j + 1) M`. -/
private def gradedMap (j : ℤ) : M.fil j →ₗ[W] M ⧸ M.fil (j + 1) :=
  (M.fil (j + 1)).mkQ ∘ₗ (M.fil j).subtype

private theorem gradedMap_apply (j : ℤ) (x : M.fil j) :
    gradedMap j x = Submodule.Quotient.mk (x : M) := (rfl)

private theorem ker_colimEval_comp_subtype (j : ℤ) :
    LinearMap.ker (colimEval j ∘ₗ (colimFil (M := M) j).subtype) =
      (colimFil (j + 1)).comap (colimFil j).subtype := by
  ext ⟨z, hz⟩
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
    Submodule.mem_comap]
  refine ⟨fun h => ?_, fun h => colimFil_succ_le_ker j h⟩
  obtain ⟨⟨x, hx⟩, w, hw, rfl⟩ := exists_eq_filColimitMk_add hz
  rw [colimEval_of_eq_add hw, Submodule.Quotient.mk_eq_zero] at h
  rw [filColimitMk_succ hx h]
  exact add_mem (filColimitMk_mem_colimFil le_rfl _) hw

private theorem range_colimEval_comp_subtype (j : ℤ) :
    LinearMap.range (colimEval j ∘ₗ (colimFil (M := M) j).subtype) =
      LinearMap.range (gradedMap (M := M) j) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨z, hz⟩, rfl⟩
    obtain ⟨x, w, hw, rfl⟩ := exists_eq_filColimitMk_add hz
    exact ⟨x, (gradedMap_apply j x).trans (colimEval_of_eq_add hw).symm⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨⟨M.filColimitMk j x, filColimitMk_mem_colimFil le_rfl x⟩, ?_⟩
    simpa [gradedMap_apply] using colimEval_of_eq_add (x := x) (zero_mem _)

private theorem length_colimFil_eq (j : ℤ) :
    Module.length W (colimFil (M := M) j) =
      Module.length W (colimFil (M := M) (j + 1)) +
        Module.length W (LinearMap.range (gradedMap (M := M) j)) := by
  rw [← range_colimEval_comp_subtype]
  refine Module.length_eq_add_of_exact (Submodule.inclusion (colimFil_succ_le j))
    (colimEval j ∘ₗ (colimFil j).subtype).rangeRestrict (Submodule.inclusion_injective _)
    (LinearMap.surjective_rangeRestrict _) (LinearMap.exact_iff.2 ?_)
  rw [LinearMap.ker_rangeRestrict, ker_colimEval_comp_subtype, Submodule.range_inclusion]

private theorem length_fil_eq (j : ℤ) :
    Module.length W (M.fil j) =
      Module.length W (M.fil (j + 1)) +
        Module.length W (LinearMap.range (gradedMap (M := M) j)) := by
  refine Module.length_eq_add_of_exact (Submodule.inclusion (M.fil_antitone (lt_add_one j).le))
    (gradedMap j).rangeRestrict (Submodule.inclusion_injective _)
    (LinearMap.surjective_rangeRestrict _) (LinearMap.exact_iff.2 ?_)
  rw [LinearMap.ker_rangeRestrict, gradedMap, LinearMap.ker_comp, Submodule.ker_mkQ,
    Submodule.range_inclusion]

private theorem length_colimFil_eq_length_fil {b : ℤ} (hb : M.fil (b + 1) = ⊥) (n : ℕ) :
    Module.length W (colimFil (M := M) (b + 1 - n)) = Module.length W (M.fil (b + 1 - n)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, sub_zero, colimFil_eq_bot hb (lt_add_one b), hb, Module.length_bot,
      Module.length_bot]
  | succ n ih =>
    have hj : b + 1 - ((n + 1 : ℕ) : ℤ) + 1 = b + 1 - n := by push_cast; ring
    rw [length_colimFil_eq, length_fil_eq]
    congr 1
    rw [hj]
    exact ih

/-- **The length of `M~`.** If the filtration of `M` has support `[a, b]`, then `M~` has the same
length as `M`: the image of `⊕_{i ≥ j} Fil^i M` in `M~` is a filtration whose graded pieces are
the `Fil^j M ⧸ Fil^(j + 1) M`. -/
theorem length_filColimit {a b : ℤ} (h : M.IsSupportedIn a b) :
    Module.length W M.FilColimit = Module.length W M := by
  have h' := h.mono (min_le_left a (b + 1)) le_rfl
  obtain ⟨n, hn⟩ : ∃ n : ℕ, min a (b + 1) = b + 1 - n := ⟨(b + 1 - min a (b + 1)).toNat, by omega⟩
  have := length_colimFil_eq_length_fil (h.fil_eq_bot (lt_add_one b)) n
  rw [← hn, colimFil_eq_top (h'.fil_eq_top le_rfl), h'.fil_eq_top le_rfl, Module.length_top,
    Module.length_top] at this
  exact this

/-- **Fontaine–Laffaille, Proposition 1.6.** For surjective `σ` fixing `ϖ` and `M` of finite
length, `M` is generating iff its total divided Frobenius map `φ_M : M~ → M` is injective. -/
theorem isGenerating_iff_injective_totalPhi [RingHomSurjective σ] [IsArtinian W M]
    [IsNoetherian W M] (hϖ : σ ϖ = ϖ) :
    M.IsGenerating ↔ Function.Injective (M.totalPhi hϖ) := by
  obtain ⟨a, b, h⟩ := M.exists_isSupportedIn
  rw [isGenerating_iff_surjective_totalPhi hϖ, (M.totalPhi hϖ).injective_iff_surjective_of_length_eq
    (by rw [length_filColimit h]; exact Module.length_ne_top) (length_filColimit h)]

/-- For surjective `σ` fixing `ϖ` and `M` of finite length, `M` is generating iff its total
divided Frobenius map `φ_M : M~ → M` is bijective. -/
theorem isGenerating_iff_bijective_totalPhi [RingHomSurjective σ] [IsArtinian W M]
    [IsNoetherian W M] (hϖ : σ ϖ = ϖ) :
    M.IsGenerating ↔ Function.Bijective (M.totalPhi hϖ) :=
  ⟨fun h => ⟨(isGenerating_iff_injective_totalPhi hϖ).1 h,
    (isGenerating_iff_surjective_totalPhi hϖ).1 h⟩,
    fun h => (isGenerating_iff_surjective_totalPhi hϖ).2 h.2⟩

end Length

end FilteredFrobeniusModule

end TauCeti
