/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Stabilizer

/-!
# Spherical vectors in coinduced representations under an Iwasawa decomposition

Let `G` be a group with subgroups `H` and `K` satisfying the Iwasawa decomposition
`∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k`. For any `H`-representation `σ : Representation A H W`,
a `K`-fixed vector `f` in the coinduction `σ.coind H.subtype` is uniquely determined by its value
`f 1` at the identity, via `f (h * k) = σ h (f 1)`; conversely, every `(H ∩ K)`-fixed vector
`w : W` extends uniquely to a `K`-fixed vector of `σ.coind H.subtype`.

When `W = A` (a one-dimensional representation of `H`), if a `K`-fixed vector `v₀` with
`v₀ 1 = 1` exists (for instance when `σ` is trivial on `H ∩ K`, by
`Representation.existsUnique_coindV_le_stabilizer_val_one_eq`), the `K`-invariants form the line
`A • v₀`. Consequently, every `G`-equivariant map `Υ : ρ → σ.coind H.subtype` sends every
`K`-fixed vector `x` to `(Υ x 1) • v₀`; and whenever `Υ x 1` is a unit (in particular, nonzero
over a field), the range of `Υ` contains every `K`-fixed vector of `σ.coind H.subtype`, so any
subrepresentation containing a `K`-fixed vector with unit value at `1` contains all `K`-fixed
vectors.

## Main results

* `Representation.coind_apply_mul_of_le_stabilizer`: for a `K`-fixed vector `f` of
  `σ.coind H.subtype`, `f (h * k) = σ h (f 1)` for `h ∈ H` and `k ∈ K`.
* `Representation.coind_eq_of_val_one_eq`: under `H * K = G`, a `K`-fixed vector of
  `σ.coind H.subtype` is uniquely determined by its value at `1`.
* `Representation.exists_coindV_le_stabilizer_val_one_eq`: every `(H ∩ K)`-fixed vector `w : W`
  extends to a `K`-fixed vector of `σ.coind H.subtype`, supported on `H * K`.
* `Representation.existsUnique_coindV_le_stabilizer_val_one_eq`: under `H * K = G`, every
  `(H ∩ K)`-fixed vector `w : W` extends uniquely to a `K`-fixed vector of `σ.coind H.subtype`.
* `Representation.coind_eq_smul_of_val_one_eq_one`: for `σ : Representation A H A`, every
  `K`-fixed vector `f` equals `f 1 • v₀` for any `K`-fixed `v₀` with `v₀ 1 = 1`.
* `Representation.IntertwiningMap.apply_coind_eq_smul`: a `G`-equivariant map `Υ` into
  `σ.coind H.subtype` satisfies `Υ x = (Υ x 1) • v₀` for every `K`-fixed vector `x`.
* `Representation.IntertwiningMap.mem_range_coind_of_isUnit_val_one`: if `Υ x 1` is a unit for
  some `K`-fixed `x`, then every `K`-fixed vector of `σ.coind H.subtype` lies in the range of `Υ`.
* `Subrepresentation.mem_of_le_stabilizer_of_isUnit_val_one`: any subrepresentation of
  `σ.coind H.subtype` containing a `K`-fixed vector with unit value at `1` contains every `K`-fixed
  vector.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* C. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §2.4.
-/

public section

namespace Representation

section Algebraic

variable {A G W : Type*} [Semiring A] [Group G] [AddCommMonoid W] [Module A W]
  {H K : Subgroup G} {σ : Representation A H W}

/-- For a `K`-fixed vector `f` of `σ.coind H.subtype`, its value at `h * k` (`h ∈ H`, `k ∈ K`) is
`σ h (f 1)`. -/
theorem coind_apply_mul_of_le_stabilizer {f : σ.coindV H.subtype}
    (hf : K ≤ (σ.coind H.subtype).stabilizer f) (h : H) {k : G} (hk : k ∈ K) :
    f.val (h * k) = σ h (f.val 1) := by
  have hk' : f.val k = f.val 1 := by
    simpa [coind_apply_coe_apply] using congrArg (fun g : σ.coindV H.subtype ↦ g.val 1) (hf hk)
  simpa [hk'] using f.property h k

/-- **Uniqueness of `K`-fixed vectors in coinduction.** Under the Iwasawa decomposition
`H * K = G`, two `K`-fixed vectors of `σ.coind H.subtype` with the same value at `1` are equal. -/
theorem coind_eq_of_val_one_eq (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    {f₁ f₂ : σ.coindV H.subtype} (hf₁ : K ≤ (σ.coind H.subtype).stabilizer f₁)
    (hf₂ : K ≤ (σ.coind H.subtype).stabilizer f₂) (h1 : f₁.val 1 = f₂.val 1) : f₁ = f₂ := by
  refine Subtype.ext (funext fun g ↦ ?_)
  obtain ⟨h, hh, k, hk, rfl⟩ := hHK g
  rw [coind_apply_mul_of_le_stabilizer hf₁ ⟨h, hh⟩ hk,
    coind_apply_mul_of_le_stabilizer hf₂ ⟨h, hh⟩ hk, h1]

/-- **Existence of a `K`-fixed vector in coinduction with prescribed value at `1`.** Every vector
`w : W` fixed by `H ∩ K` is the value at `1` of a `K`-fixed vector of `σ.coind H.subtype`,
supported on `H * K` with value `σ h w` on `h * K`. -/
theorem exists_coindV_le_stabilizer_val_one_eq {w : W}
    (hw : ∀ h : H, (h : G) ∈ K → σ h w = w) :
    ∃ f : σ.coindV H.subtype, K ≤ (σ.coind H.subtype).stabilizer f ∧ f.val 1 = w := by
  classical
  let F : G → W := fun g ↦
    if hg : ∃ h : H, (h : G)⁻¹ * g ∈ K then σ hg.choose w else 0
  have hF {g : G} {h : H} (hh : (h : G)⁻¹ * g ∈ K) : F g = σ h w := by
    have hg : ∃ h : H, (h : G)⁻¹ * g ∈ K := ⟨h, hh⟩
    simp only [F, hg, ↓reduceDIte]
    exact apply_eq_apply_of_inv_mul_mem σ hw hg.choose_spec hh
  have hF0 {g : G} (hg : ¬∃ h : H, (h : G)⁻¹ * g ∈ K) : F g = 0 := by
    simp only [F, hg, ↓reduceDIte]
  have hcov : F ∈ σ.coindV H.subtype := by
    refine mem_coindV.2 fun h g ↦ ?_
    rw [Subgroup.subtype_apply]
    by_cases hg : ∃ h' : H, (h' : G)⁻¹ * g ∈ K
    · obtain ⟨h', hh'⟩ := hg
      rw [hF hh', hF (g := h * g) (h := h * h') (by simpa [mul_assoc] using hh'), map_mul,
        mul_apply_eq_comp]
    · have hg' : ¬∃ h' : H, (h' : G)⁻¹ * (h * g) ∈ K := fun ⟨h', hh'⟩ ↦
        hg ⟨h⁻¹ * h', by simpa [mul_assoc] using hh'⟩
      rw [hF0 hg', hF0 hg, map_zero]
  refine ⟨⟨F, hcov⟩, fun k hk ↦ mem_stabilizer.2 (Subtype.ext (funext fun g ↦ ?_)), ?_⟩
  · rw [coind_apply_coe_apply]
    by_cases hg : ∃ h : H, (h : G)⁻¹ * g ∈ K
    · obtain ⟨h, hh⟩ := hg
      exact (hF (by simpa [mul_assoc] using K.mul_mem hh hk)).trans (hF hh).symm
    · refine (hF0 fun ⟨h, hh⟩ ↦ hg ⟨h, ?_⟩).trans (hF0 hg).symm
      simpa [mul_assoc] using K.mul_mem hh (K.inv_mem hk)
  · exact (hF (h := 1) (by simp)).trans (by simp)

/-- **Existence and uniqueness of `K`-fixed vectors in coinduction.** Under `H * K = G`, every
vector `w : W` fixed by `H ∩ K` extends uniquely to a `K`-fixed vector of `σ.coind H.subtype`. -/
theorem existsUnique_coindV_le_stabilizer_val_one_eq
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) {w : W}
    (hw : ∀ h : H, (h : G) ∈ K → σ h w = w) :
    ∃! f : σ.coindV H.subtype, K ≤ (σ.coind H.subtype).stabilizer f ∧ f.val 1 = w := by
  obtain ⟨f, hf, h1⟩ := exists_coindV_le_stabilizer_val_one_eq hw
  exact ⟨f, ⟨hf, h1⟩, fun f' ⟨hf', h1'⟩ ↦ coind_eq_of_val_one_eq hHK hf' hf (h1'.trans h1.symm)⟩

end Algebraic

section SphericalLine

variable {A G : Type*} [Semiring A] [Group G] {H K : Subgroup G} {σ : Representation A H A}

/-- **One-dimensionality of the spherical line.** For a one-dimensional representation
`σ : Representation A H A` and `H * K = G`, every `K`-fixed vector `f` of `σ.coind H.subtype`
is the scalar multiple `f 1 • v₀` of any `K`-fixed vector `v₀` with `v₀ 1 = 1`. -/
theorem coind_eq_smul_of_val_one_eq_one (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    {v₀ f : σ.coindV H.subtype} (hv₀ : K ≤ (σ.coind H.subtype).stabilizer v₀)
    (hv₀1 : v₀.val 1 = 1) (hf : K ≤ (σ.coind H.subtype).stabilizer f) :
    f = f.val 1 • v₀ :=
  coind_eq_of_val_one_eq hHK hf (hv₀.trans ((σ.coind H.subtype).le_stabilizer_smul _ v₀))
    (by simp [hv₀1])

end SphericalLine

section Intertwining

variable {A G V : Type*} [Semiring A] [Group G] [AddCommMonoid V] [Module A V]
  {H K : Subgroup G} {ρ : Representation A G V} {σ : Representation A H A}

/-- Under `H * K = G`, if `v₀` is a `K`-fixed vector of `σ.coind H.subtype` with `v₀ 1 = 1`, a
`G`-equivariant map `Υ : ρ → σ.coind H.subtype` sends every `K`-fixed vector `x` to
`(Υ x 1) • v₀`. -/
theorem IntertwiningMap.apply_coind_eq_smul (Υ : ρ.IntertwiningMap (σ.coind H.subtype))
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) {v₀ : σ.coindV H.subtype}
    (hv₀ : K ≤ (σ.coind H.subtype).stabilizer v₀) (hv₀1 : v₀.val 1 = 1)
    {x : V} (hx : K ≤ ρ.stabilizer x) :
    Υ x = (Υ x).val 1 • v₀ :=
  coind_eq_smul_of_val_one_eq_one hHK hv₀ hv₀1 (hx.trans (Υ.stabilizer_le x))

/-- **Spherical line in the image of an intertwiner.** If a `G`-equivariant map
`Υ : ρ → σ.coind H.subtype` takes a unit value at `1` on some `K`-fixed vector `x`, then every
`K`-fixed vector of `σ.coind H.subtype` lies in the range of `Υ`. -/
theorem IntertwiningMap.mem_range_coind_of_isUnit_val_one
    (Υ : ρ.IntertwiningMap (σ.coind H.subtype))
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    {x : V} (hx : K ≤ ρ.stabilizer x) (hu : IsUnit ((Υ x).val 1))
    {f : σ.coindV H.subtype} (hf : K ≤ (σ.coind H.subtype).stabilizer f) :
    f ∈ LinearMap.range Υ.toLinearMap := by
  obtain ⟨u, hu⟩ := hu
  refine ⟨(f.val 1 * (u⁻¹ : Aˣ)) • x, ?_⟩
  rw [IntertwiningMap.toLinearMap_apply]
  refine coind_eq_of_val_one_eq hHK
    ((hx.trans (ρ.le_stabilizer_smul _ x)).trans (Υ.stabilizer_le _)) hf ?_
  simp [map_smul, ← hu, mul_assoc]

end Intertwining

end Representation

namespace Subrepresentation

variable {A G : Type*} [Semiring A] [Group G] {H K : Subgroup G} {σ : Representation A H A}

/-- **Subrepresentation spherical-line containment.** Under `H * K = G`, if a subrepresentation `M`
of `σ.coind H.subtype` contains a `K`-fixed vector whose value at `1` is a unit, then `M` contains
every `K`-fixed vector of `σ.coind H.subtype`. -/
theorem mem_of_le_stabilizer_of_isUnit_val_one (M : Subrepresentation (σ.coind H.subtype))
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) {f₀ : σ.coindV H.subtype} (hf₀M : f₀ ∈ M)
    (hf₀ : K ≤ (σ.coind H.subtype).stabilizer f₀) (hu : IsUnit (f₀.val 1))
    {f : σ.coindV H.subtype} (hf : K ≤ (σ.coind H.subtype).stabilizer f) : f ∈ M := by
  obtain ⟨⟨x, hxM⟩, hx⟩ := M.subtype.mem_range_coind_of_isUnit_val_one hHK
    (x := ⟨f₀, hf₀M⟩) (by simpa [Subrepresentation.stabilizer_toRepresentation] using hf₀)
    (by simpa using hu) hf
  simpa [← hx] using hxM

end Subrepresentation
